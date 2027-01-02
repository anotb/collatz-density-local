/* Integer proposal rows, with either one sign or paired signs.
   The marked branch takes the maximum over the three lifts. */
#include "wire.h"
#include <string.h>

enum {S=1u<<30, H=6561, BLOCK=64};
static uint32_t share[243];
static unsigned char packed[4*H*BLOCK];

static uint32_t update(const uint32_t *other, uint32_t old, unsigned x, unsigned third) {
    unsigned z=(2*x-1)/3;
    if (z>=third) z-=third;
    uint64_t p=share[x%243], top=other[z];
    if (other[z+third]>top) top=other[z+third];
    if (other[z+2*third]>top) top=other[z+2*third];
    return (uint32_t)(((S-p)*old+p*top+4ULL*S-1)>>30);
}
static void step(uint32_t *out, const uint32_t *v, const uint32_t *other, unsigned n) {
    unsigned mid=(n+1)/2;
    for (unsigned x=0; x<mid; ++x) out[x]=v[2*x];
    for (unsigned x=mid; x<n; ++x) out[x]=v[2*x-n];
    for (unsigned i=0; i<n; i+=9) {
        out[i+2]=update(other,out[i+2],i+2,n/3);
        out[i+8]=update(other,out[i+8],i+8,n/3);
    }
}
static void emit(const uint32_t *v, unsigned pitch, unsigned stride) {
    /* Row i uses low residue 9*(i/2)+2 or 9*(i/2)+8.
       Inside a row the high coordinate moves by 2^(-time) modulo 6561. */
    unsigned rows=2*(pitch/9);
    for (unsigned first=0; first<rows; first+=BLOCK) {
        unsigned size=rows-first;
        if (size>BLOCK) size=BLOCK;
        for (unsigned h=0; h<H; ++h) {
            const uint32_t *src=v+pitch*(h*stride%H)+9*(first/2);
            for (unsigned j=0; j<size; j+=2) {
                put_word(packed+4*(j*H+h),src[9*(j/2)+2]);
                put_word(packed+4*((j+1)*H+h),src[9*(j/2)+8]);
            }
        }
        send_bytes(packed,4*H*size);
    }
}
int main(void) {
    start_binary();
    unsigned lanes=read_word(), n=read_word(), dates=read_word();
    require((lanes==1 || lanes==2) && (n==43046721 || n==1594323) && dates<=71);
    for (unsigned i=0; i<243; ++i) {
        share[i]=read_word();
        require(share[i]<=S);
    }
    size_t bytes=(size_t)lanes*n*sizeof(uint32_t);
    uint32_t *v=(uint32_t *)malloc(bytes), *out=(uint32_t *)malloc(bytes);
    require(v!=NULL && out!=NULL);
    for (unsigned j=0; j<lanes; ++j) {
        uint32_t *row=v+j*n;
        for (unsigned x=0; x<2187; ++x) {
            row[x]=read_word();
            require(row[x]<=S);
        }
        for (unsigned x=2187; x<n; x+=2187)
            memcpy(row+x,row,2187*sizeof(uint32_t));
    }
    unsigned stride=1;
    for (unsigned t=1; t<=dates; ++t) {
        ready();
        stride=stride*3281%H;
        for (unsigned j=0; j<lanes; ++j) {
            step(out+j*n,v+j*n,v+(lanes-1-j)*n,n);
            emit(out+j*n,n/H,stride);
        }
        uint32_t *swap=v;
        v=out;
        out=swap;
    }
    free(v);
    free(out);
    return 0;
}
