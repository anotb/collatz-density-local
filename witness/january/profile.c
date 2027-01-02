/* Predictor for the rounded 17-trit profile.  The driver applies the sparse
   correction before checking the pages.  These operations do not certify a
   single inequality.  The integer checks on the corrected pages do that. */
#include "wire.h"
#include <math.h>
#include <float.h>

enum { LOW=177147, HIGH=729, THIRD=243, N=LOW*HIGH, COUNT=2*(N/3) };
static const double a = 0.27700808696623147, b = 1.4556618691944119;
static const double c = 0.76613751711830669, rate = 1.0106372074044601;
static float *f;

/* Each low residue owns a row with 729 high digits.  Columns are traversed
   by a cyclic stride. A multiple of 3 is represented by a times its successor. */
typedef struct { uint32_t floor, stride; } column;
typedef struct { column left, right, one, two; } triple;
static triple route[LOW];

static unsigned row(unsigned x) {
    return HIGH*(2*(x%LOW/3) + x%3 - 1);
}
static unsigned next(unsigned k, unsigned stride) {
    unsigned p = k+stride;
    return p < HIGH ? p : p-HIGH;
}
static column col(uint64_t x, unsigned stride) {
    column p = { (unsigned)(x%N), stride%HIGH };
    return p;
}
static void routes(void) {
    /* The zero-digit representatives are the orbit of x -> 64x+21.
       Positions i + LOW*j on this orbit are affine in j modulo 3*N. */
    uint64_t x=0, y=0;
    for (unsigned i=0; i<LOW; ++i) y = (64*y+21)%(3*N);
    for (unsigned i=0; i<LOW; ++i) {
        unsigned step = (unsigned)((y+3*N-x)%(3*N))/(3*LOW);
        require(x%3==0 && y%(3*LOW)==x%(3*LOW) && step%3!=0);
        triple *r = route+i;
        r->left = col(16*(x/3)+1, 16*step);
        r->right = col(32*(x/3)+3, 32*step);
        r->one = col(4*x+1, 12*step);
        r->two = col(16*x+5, 48*step);
        x = (64*x+21)%(3*N);
        y = (64*y+21)%(3*N);
    }
}
static void get(column p, double *v) {
    double factor=1;
    if (p.floor%3==0) {
        p=col(4*p.floor+1,4*p.stride);
        factor=a;
    }
    const float *src=f+row(p.floor);
    unsigned k=p.floor/LOW;
    for (unsigned j=0; j<HIGH; ++j) {
        v[j]=factor*src[k];
        k=next(k,p.stride);
    }
}
static void put(column p, const double *v) {
    float *dest=f+row(p.floor);
    unsigned k=p.floor/LOW;
    for (unsigned j=0; j<THIRD; ++j) {
        dest[k]=(float)(v[j]/rate);
        k=next(k,p.stride);
    }
}
static double inverse_power(double x) {
    double t=1/x;
    t*=t; t*=t; t*=t; t*=t;
    return t;
}
static double power_mean(double s) {
    return sqrt(sqrt(sqrt(sqrt(3/s))));
}
static void sweep(void) {
    double x[HIGH], y[HIGH], carry[HIGH]={0}, first[THIRD], second[THIRD];
    for (int i=11; i>=0; --i) {
        get(route[i].left,x);
        get(route[i].right,y);
        for (unsigned j=0; j<HIGH; ++j) {
            unsigned z=next(j,1);
            carry[j]=a*(c*x[z]+a*(b*y[z]+a*carry[j]));
        }
    }
    for (int i=LOW-1; i>=0; --i) {
        get(route[i].left,x);
        get(route[i].right,y);
        for (unsigned j=0; j<THIRD; ++j) {
            double r=0, s=0;
            for (unsigned k=j; k<HIGH; k+=THIRD) {
                double m=b*y[k]+a*carry[k], n=c*x[k]+a*m;
                carry[k]=a*n;
                r+=inverse_power(n);
                s+=inverse_power(m);
            }
            first[j]=power_mean(r);
            second[j]=power_mean(s);
        }
        put(route[i].one,first);
        put(route[i].two,second);
    }
}
static void output_pages(void) {
    double peak=0;
    for (unsigned j=0; j<COUNT; ++j) if (f[j]>peak) peak=f[j];
    require(peak>0);
    unsigned char buf[3*6562];
    for (unsigned i=0; i<243; ++i) if (i%3) {
        for (unsigned j=0; j<81; ++j) {
            buf[0]=(unsigned char)j; buf[1]=buf[2]=0;
            for (unsigned k=0; k<6561; ++k) {
                unsigned x=i+243*j+19683*k;
                double y=f[row(x)+x/LOW];
                uint64_t u=(uint64_t)((y/peak)*4294967296.0);
                if (u>UINT32_MAX) u=UINT32_MAX;
                unsigned value=(unsigned)((3*u+4)/8), z=0;
                while ((value>>z)>=65536) ++z;
                unsigned m=(2*value+(1u<<z))>>(z+1);
                if (m==65536) { m=32768; ++z; }
                require(m>=32768 && z<=15);
                buf[3*k+3]=(unsigned char)m;
                buf[3*k+4]=(unsigned char)(m>>8);
                buf[3*k+5]=(unsigned char)z;
            }
            send_bytes(buf,sizeof buf);
        }
    }
}
int main(void) {
    start_binary();
    require(FLT_RADIX==2 && FLT_MANT_DIG==24 && DBL_MANT_DIG==53 && FLT_EVAL_METHOD==0);
    routes();
    f=(float *)malloc(COUNT*sizeof(float));
    require(f!=NULL);
    for (unsigned j=0; j<COUNT; ++j) f[j]=1;
    for (int i=0; i<45; ++i) { ready(); sweep(); }
    output_pages();
    free(f);
    return 0;
}
