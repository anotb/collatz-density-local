/* Generate the power certificate used by the 18-trit theorem.
 * Only integer operations. All proposed numbers are checked by Lean.
 * Running without an explicit output argument prints the usage message.
 * Compile with -O3 and set POWER_HEIGHT=10 to run the small test.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif
#ifndef POWER_HEIGHT
#define POWER_HEIGHT 18
#endif
#if (POWER_HEIGHT < 6) || (POWER_HEIGHT > 18)
#error Invalid trit depth
#endif
typedef uint32_t I;
typedef uint64_t U;
static const I ceiling = (1U << 27) - 1;
typedef struct { U a, b, d; } Weights;
static const Weights first = {76422811U, 206830293U, 387634642U};
static const Weights second = {76501058U, 206874221U, 387518636U};
static I pow3(I n) { I v=1; while (n--) v*=3; return v; }
static inline I min2(I a, I b) { return a<b ? a : b; }
static inline I truncate28(U x) { return min2((I)(x >> 28), ceiling); }
static inline I next(I x, I s, I m) { x+=s; return x>=m ? x-m : x; }
static I *space(I n) {
    I *x=(I*)malloc((size_t)n*sizeof(I));
    if (!x) { fprintf(stderr,"Not enough memory for a row\n"); exit(2); }
    return x;
}
static I M,L,N,block,lanes;
/* The top credit row feeds back into itself. Traverse the inverse
 * permutation of y -> 4y+1, after 48 transient steps. */
static void top(I *out, const I *u, const I *v, Weights w) {
    I x=0,t=0;
    for (int i=-48;i<(int)M;++i) {
        U z=w.a*t;
        if (x%3==1) z+=w.b*u[((4*x-1)/3)%L];
        if (x%3==2) z+=w.d*v[((2*x-1)/3)%L];
        t=truncate28(z);
        if (i>=0) out[x]=t;
        I y=x ? x-1 : M-1;
        x=(y+((0U-y*M)&3U)*M)>>2;
    }
}
static void lower(I *out, const I *up, const I *u, const I *v, Weights w) {
    I i=1,j=1,k=1;
    if (!v) {
        for (I h=0;h<M;++h) {
            out[h]=truncate28(w.a*up[i]);
            i=next(i,4,M);
        }
        return;
    }
    for (I h=0;h<L;++h) {
        out[3*h]=truncate28(w.a*up[i]);
        i=next(i,4,M);
        out[3*h+1]=truncate28(w.a*up[i]+w.b*u[j]);
        i=next(i,4,M);
        out[3*h+2]=truncate28(w.a*up[i]+w.d*v[k]);
        i=next(i,4,M);
        j=next(j,4,L); k=next(k,2,L);
    }
}
/* Transpose to the 64-bit lane layout of WideSpeed.words. The last
 * high half of each row is padding. */
static void packet(const char *dir, int c, int j, const I *a) {
    FILE *dest=stdout;
    if (dir) {
        char path[2048];
        int n=snprintf(path,sizeof(path),"%s/WideD%02d%02d.bin",dir,c,j);
        if (n<0 || n>=(int)sizeof(path)) exit(3);
        dest=fopen(path,"wbx");
        if (!dest) { fprintf(stderr,"Cannot create %s\n",path); exit(3); }
    }
    I *row=space(lanes*2);
    I m=j<9 ? 9 : 3, col=(I)j%m;
    for (I i=0;i<block;++i) {
        row[2*lanes-1]=0;
        for (I k=0;k<N;++k) {
            I x=a[col+m*(i+k*block)];
            if (POWER_HEIGHT==18 && (x==0 || x >= (1U<<25))) exit(4);
            row[k<lanes ? 2*k : 2*(k-lanes)+1]=4*x;
        }
        if (fwrite(row,8,lanes,dest)!=lanes) exit(5);
    }
    free(row);
    if (dir && fclose(dest)) exit(6);
}
int main(int argc, char **argv) {
    if (argc!=2) {
        fprintf(stderr,"usage: power <new output directory or --stream>\n");
        return 1;
    }
    const char *dir=strcmp(argv[1],"--stream") ? argv[1] : NULL;
    I one=1;
    if (*(unsigned char*)&one!=1) { fprintf(stderr,"Little-endian output required\n"); return 1; }
#ifdef _WIN32
    if (!dir) _setmode(_fileno(stdout),_O_BINARY);
#endif
    M=pow3(POWER_HEIGHT); L=M/3; N=pow3(POWER_HEIGHT/2);
    block=M/(9*N); lanes=(N+1)/2;
    I *low[10];
    for (int i=0;i<10;++i) {
        low[i]=space(L);
        for (I k=0;k<L;++k) low[i][k]=1U<<20;
    }
    /* Work down the credits. A row is last needed two rows later,
       so a rotating set of three buffers suffices. */
    I *ring[3]={space(M),space(M),space(M)};
    clock_t start=clock();
    for (int iteration=1;iteration<=100;++iteration) {
        Weights w=iteration<=65 ? first : second;
        I minval=ceiling,maxval=0,root=0;
        int margin=(int)ceiling;
        for (int c=9;c>=0;--c) {
            I *u=low[c],*v=c ? low[c-1] : NULL,*out=ring[c%3];
            if (c==9) top(out,u,v,w);
            else lower(out,ring[min2((I)c+2,9)%3],u,v,w);
            if (c==1) root=out[5];
            for (I k=0;k<L;++k) {
                I x=min2(out[k],min2(out[k+L],out[k+2*L]));
                if (iteration==100) {
                    if ((int)x-(int)u[k]<margin) margin=(int)x-(int)u[k];
                    minval=min2(x,minval);
                    for (I a=0;a<3;++a) if (out[k+a*L]>maxval) maxval=out[k+a*L];
                }
                u[k]=x;
            }
            if (iteration==100)
                for (int j=0;j<12;++j) packet(dir,c,j,j<9 ? out : u);
        }
        if (iteration%5==0) {
            fprintf(stderr,"sweep %d root %u elapsed %.1f CPU seconds\n",iteration,root,
                (clock()-start)/(double)CLOCKS_PER_SEC);
            fflush(stderr);
        }
        if (iteration==100) {
            fprintf(stderr,"minimum %u maximum %u low margin %d\n",minval,maxval,margin);
            if (POWER_HEIGHT==18 && (minval!=39151 || maxval!=30026546 || root!=569691 || margin!=3)) return 8;
        }
    }
    for (int i=0;i<10;++i) free(low[i]);
    for (int i=0;i<3;++i) free(ring[i]);
    if (!dir && fflush(stdout)) return 7;
    return 0;
}
