// Author: Nawaf Mujtaba (Project OMEGA-850)
/* OMEGA-850 / Frontier 1 statistics, v2 (spf-based, low memory).
 * For y in [2, N-2] with y, y+1, y+2 all nonsquarefree:
 *   r_i = rad(y+i); R = lcm(r0,r1,r2) exact 128-bit;
 *   sA_i = product of distinct primes p with p^2 | (y+i)   (per-member A_i)
 *   B   = product of distinct primes p with p^2 | SOME member, counted once
 *         (= sA0*sA1*sA2 / gcd(sA0,sA2); shared odd primes impossible)
 *   M   = R / (sA0*sA1*sA2)   when integral (else recorded separately)
 *   Mp  = R / B               (always integral; the "clean" global version)
 * Stats reported overall and split by parity of y.
 * Solutions (k=1 necessary condition R<y): count triples with R<y and check
 *   primes(s_i) subset primes(r_i) for x = y-R  (exact k=1 solution test).
 * Memory: 2 arrays x 4 bytes x (N+3).  N=1e8 -> ~810 MB.
 * Usage: ./frontier2 N
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

typedef __int128 i128;
static uint32_t *spf, *sqp;   /* smallest prime factor; squared-prime product */
static uint64_t N;

static uint64_t gcd64(uint64_t a, uint64_t b){ while(b){uint64_t t=a%b;a=b;b=t;} return a; }

/* rad(n) computed from spf on the fly */
static uint64_t radn(uint64_t n){
    uint64_t r=1;
    while(n>1){ uint32_t p=spf[n]; r*=p; while(n>1 && spf[n]==p){ n/=p; } }
    return r;
}

static int has_spf2(uint64_t n, uint32_t p){ /* does p^2 | n? */
    int c=0;
    while(n%p==0){ n/=p; c++; if(c>=2) return 1; }
    return 0;
}

int main(int argc, char **argv){
    N = (argc>1) ? strtoull(argv[1],NULL,10) : 100000000ULL;
    spf = (uint32_t*)malloc((N+3)*sizeof(uint32_t));
    sqp = (uint32_t*)malloc((N+3)*sizeof(uint32_t));
    if(!spf||!sqp){ fprintf(stderr,"alloc failed\n"); return 1; }
    for(uint64_t n=0;n<N+3;n++){ spf[n]=0; sqp[n]=1; }
    fprintf(stderr,"sieving spf...\n");
    for(uint64_t p=2;p*p<N+3;p++){
        if(spf[p]==0){
            for(uint64_t m=p*p;m<N+3;m+=p) if(spf[m]==0) spf[m]=(uint32_t)p;
        } else if(spf[p]==(uint32_t)p) {
            /* not prime, skip */
        }
    }
    for(uint64_t n=2;n<N+3;n++) if(spf[n]==0) spf[n]=(uint32_t)n;
    fprintf(stderr,"spf done; building sqp...\n");
    /* sqp[n] = product of distinct primes p with p^2 | n */
    for(uint64_t p=2;p*p<N+3;p++){
        if(spf[p]==(uint32_t)p){
            for(uint64_t m=p*p;m<N+3;m+=p*p) sqp[m]*=(uint32_t)p;
        }
    }
    fprintf(stderr,"sqp done\n");

    uint64_t cnt=0, cnt_even=0, cnt_odd=0;
    uint64_t cnt_Rlt=0, cnt_sol=0, cnt_allpow=0;
    i128 minMp=(i128)1<<100; uint64_t minMp_y=0;
    i128 minM_int=(i128)1<<100; uint64_t minM_int_y=0;
    uint64_t n_Mint_even=0, n_Mint_odd=0;
    uint64_t cnt_Mpeq1=0;
    for(uint64_t y=2;y<=N-2;y++){
        uint64_t r0=radn(y), r1=radn(y+1), r2=radn(y+2);
        int ns=(r0!=y)+(r1!=y+1)+(r2!=y+2);
        if(ns!=3) continue;
        cnt++;
        if(y&1) cnt_odd++; else cnt_even++;
        uint64_t g01=gcd64(r0,r1);
        uint64_t L=r0/g01*r1;
        uint64_t g2=gcd64(L%r2,r2);
        i128 R=(i128)(L/g2)*r2;
        i128 sA=(i128)sqp[y]*sqp[y+1]; sA*=(i128)sqp[y+2];
        i128 s0=sqp[y], s1=sqp[y+1], s2=sqp[y+2];
        i128 g02=gcd64((uint64_t)s0,(uint64_t)s2);
        i128 B=sA/g02;
        i128 Mp=R/B;   /* integral */
        if(Mp<minMp){minMp=Mp;minMp_y=y;}
        if(Mp==1) cnt_Mpeq1++;
        if(R % sA == 0){
            i128 M=R/sA;
            if(y&1) n_Mint_odd++; else n_Mint_even++;
            if(M<minM_int){minM_int=M;minM_int_y=y;}
        }
        /* powerful triple test: n powerful iff rad(n) == sqp(n)*(unused exp1 primes)... use: primes of n all in sqp */
        /* check per member: every prime factor has exponent>=2 via sqp==rad test */
        uint64_t p0=sqp[y], p1=sqp[y+1], p2=sqp[y+2];
        if(p0==r0 && p1==r1 && p2==r2) cnt_allpow++;
        if(R<(i128)y){
            cnt_Rlt++;
            uint64_t R64=(uint64_t)R, x=y-R64;
            if(x>=1){
                /* exact k=1 solution test */
                uint64_t sx0=radn(x), sx1=radn(x+1), sx2=radn(x+2);
                if(sx0==r0 && sx1==r1 && sx2==r2) cnt_sol++;
            }
        }
    }
    fprintf(stderr,"done\n");
    printf("N=%llu\n",(unsigned long long)N);
    printf("all-nonsquarefree triples:      %llu  (even y: %llu, odd y: %llu)\n",(unsigned long long)cnt,(unsigned long long)cnt_even,(unsigned long long)cnt_odd);
    printf("triples with R < y:             %llu\n",(unsigned long long)cnt_Rlt);
    printf("k=1 solutions (x = y-R >= 1):   %llu\n",(unsigned long long)cnt_sol);
    printf("all-powerful (Erdos-Mollin-Walsh) triples: %llu\n",(unsigned long long)cnt_allpow);
    printf("min Mp = R/B (uniform def):     "); { char buf[64]; i128 v=minMp; int bi=0; while(v){buf[bi++]='0'+(int)(v%10); v/=10;} buf[bi]=0; for(int a=0,b=bi-1;a<b;a++,b--){char c=buf[a];buf[a]=buf[b];buf[b]=c;} printf("%s",buf); } printf("  at y=%llu\n",(unsigned long long)minMp_y);
    printf("Mp == 1 occurrences:            %llu\n",(unsigned long long)cnt_Mpeq1);
    printf("min M = R/(A0A1A2) (when integral): %lld  at y=%llu  (integrals: even %llu, odd %llu)\n",(long long)minM_int,(unsigned long long)minM_int_y,(unsigned long long)n_Mint_even,(unsigned long long)n_Mint_odd);
    free(spf); free(sqp);
    return 0;
}
