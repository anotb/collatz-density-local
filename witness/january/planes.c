/* Six plane proposals. The scale and four rank planes use integer arithmetic.
   The root plane uses binary64, followed by the same digest check. */
#include "wire.h"
#include <float.h>
#include <math.h>

enum { ROWS=486, H=729, BILLION=1000000000 };
typedef struct { uint64_t a; uint32_t b,c; } coeff;
typedef struct { unsigned skip,mark; } edges;
static coeff weights[ROWS];

static void root_plane(const edges *at, uint32_t *out, unsigned len) {
    require(FLT_RADIX==2 && DBL_MANT_DIG==53 && FLT_EVAL_METHOD==0);
    double b[ROWS], c[ROWS];
    double *v=(double *)malloc(len*sizeof(double)), *w=(double *)malloc(len*sizeof(double));
    require(v!=NULL && w!=NULL);
    for (unsigned j=0; j<ROWS; ++j) {
        b[j]=weights[j].b/(double)BILLION;
        c[j]=weights[j].c/(double)BILLION;
    }
    unsigned third=len/3;
    for (unsigned i=0; i<len; ++i) v[i]=1;
    for (unsigned it=1; it<=220; ++it) {
        double low=DBL_MAX, lo=DBL_MAX, hi=0;
        for (unsigned i=0; i<len; ++i) {
            unsigned m=at[i].mark;
            double top=v[m];
            if (v[m+third]>top) top=v[m+third];
            if (v[m+2*third]>top) top=v[m+2*third];
            w[i]=b[i%ROWS]*v[at[i].skip]+c[i%ROWS]*top;
            if (w[i]<low) low=w[i];
        }
        if (it%10==0) {
            for (unsigned i=0; i<len; ++i) {
                double ratio=w[i]/v[i];
                if (ratio<lo) lo=ratio;
                if (ratio>hi) hi=ratio;
            }
            if (hi-lo<2e-10) break;
        }
        double factor=1/low;
        for (unsigned i=0; i<len; ++i) v[i]=w[i]*factor;
    }
    double low=DBL_MAX;
    for (unsigned i=0; i<len; ++i) if (v[i]<low) low=v[i];
    for (unsigned i=0; i<len; ++i) out[i]=(uint32_t)nearbyint(v[i]/low*BILLION);
    free(v);
    free(w);
}
static void integer_plane(const edges *at, uint32_t *v, unsigned len, int scale) {
    uint32_t *w=(uint32_t *)malloc(len*sizeof(uint32_t));
    require(w!=NULL);
    uint64_t d=scale ? 300000000 : BILLION;
    unsigned third=len/3;
    for (unsigned i=0; i<len; ++i) v[i]=scale ? 0 : BILLION;
    for (unsigned it=0; it<(scale ? 680u : 175u); ++it) {
        uint32_t low=UINT32_MAX;
        for (unsigned i=0; i<len; ++i) {
            unsigned m=at[i].mark;
            uint64_t top=v[m];
            if (v[m+third]>top) top=v[m+third];
            if (v[m+2*third]>top) top=v[m+2*third];
            const coeff *r=weights+i%ROWS;
            uint64_t sum=r->a+(uint64_t)r->b*v[at[i].skip]+r->c*top;
            uint64_t u=(sum+(scale ? d-1 : 0))/d;
            require(u<=UINT32_MAX);
            w[i]=(uint32_t)u;
            if (w[i]<low) low=w[i];
        }
        if (scale) {
            for (unsigned i=0; i<len; ++i) v[i]=w[i];
        } else {
            require(low>0);
            for (unsigned i=0; i<len; ++i) v[i]=(uint32_t)(d*w[i]/low);
        }
    }
    free(w);
}
int main(void) {
    start_binary();
    unsigned mode=read_word();
    require(mode<=2);
    for (unsigned j=0; j<ROWS; ++j) {
        uint64_t lo=read_word();
        weights[j].a=lo+((uint64_t)read_word()<<32);
        weights[j].b=read_word();
        weights[j].c=read_word();
    }
    ready();
    unsigned n=mode==0 ? 1594323 : (mode==1 ? 531441 : 4782969);
    unsigned len=2*(n/3);
    edges *at=(edges *)malloc(len*sizeof(edges));
    uint32_t *v=(uint32_t *)malloc(len*sizeof(uint32_t));
    require(at!=NULL && v!=NULL);
    for (unsigned i=0; i<len; ++i) {
        unsigned x=(3*i)/2+1;
        at[i].skip=2*((2*x)%n)/3;
        at[i].mark=2*(((2*x-1)/3)%(n/3))/3;
    }
    if (!mode) root_plane(at,v,len);
    else integer_plane(at,v,len,mode==1);
    unsigned char bytes[4*H];
    for (unsigned i=0; i<len/H; ++i) {
        for (unsigned k=0; k<H; ++k) put_word(bytes+4*k,v[i+k*(len/H)]);
        send_bytes(bytes,sizeof bytes);
    }
    free(at);
    free(v);
    return 0;
}
