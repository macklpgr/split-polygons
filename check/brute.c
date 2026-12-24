/* Brute force, from the definitions, for
     sum_v C(K - s_+(v), L - c(v)) <= C(K-1, L),   0 <= L < K,  K = max s, max s + 1,
   over colourings of the triples of {0,..,n-1}. Paths are enumerated one by one.
   No recurrence for path lengths is used, so this shares nothing with the proof.
   usage: brute n            every colouring (n <= 6)
          brute n N seed     N random colourings */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int n, id[12][12][12];
static long bin[40][40];
static uint64_t rs;
static uint64_t rnd(void){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static long tight=0, strict=0, total=0;
static void check(const unsigned char*col){
  int best[2][12]; int thr[12][12]; /* thr[v][e]: longest positive path ending at e that contains v */
  memset(best,0,sizeof best); memset(thr,-1,sizeof thr);
  int nthr[12][12]; memset(nthr,-1,sizeof nthr);
  for(int S=1;S<(1<<n);S++){
    int p[12],m=0; for(int i=0;i<n;i++) if(S>>i&1) p[m++]=i;
    int ok[2]={1,1};
    for(int i=0;i+2<m;i++) ok[!col[id[p[i]][p[i+1]][p[i+2]]]]=0;
    /* ok[1]: all triples positive, ok[0]: all triples negative */
    int e=p[m-1], len=m-1;
    if(ok[1]){ if(len>best[1][e])best[1][e]=len; for(int i=0;i<m;i++) if(len>thr[p[i]][e])thr[p[i]][e]=len; }
    if(ok[0]){ if(len>best[0][e])best[0][e]=len; for(int i=0;i<m;i++) if(len>nthr[p[i]][e])nthr[p[i]][e]=len; }
  }
  int sp[12],s[12],K=0;
  for(int v=0;v<n;v++){ sp[v]=s[v]=0;
    for(int e=v;e<n;e++){
      if(thr[v][e]>=0 && thr[v][e]+best[0][e]>sp[v]) sp[v]=thr[v][e]+best[0][e];
      if(nthr[v][e]>=0 && nthr[v][e]+best[1][e]>s[v]) s[v]=nthr[v][e]+best[1][e];
    }
    if(sp[v]>s[v]) s[v]=sp[v];
    if(s[v]>K)K=s[v]; if(sp[v]<s[v]) strict++;
  }
  for(int k=K;k<=K+1;k++) for(int L=0;L<k;L++){
    long a=0,b=0;
    for(int v=0;v<n;v++) if(L>=best[1][v]){ a+=bin[k-sp[v]][L-best[1][v]]; b+=bin[k-s[v]][L-best[1][v]]; }
    if(a>bin[k-1][L] || b>a){ printf("FAIL n=%d K=%d L=%d plus=%ld full=%ld bound=%ld\n",n,k,L,a,b,bin[k-1][L]); exit(1); }
    if(L>0&&L<k-1&&a==bin[k-1][L]) tight++;
  }
  total++;
}
int main(int c,char**v){
  n=atoi(v[1]); int t=0; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)id[i][j][k]=t++;
  for(int i=0;i<40;i++){bin[i][0]=1;for(int j=1;j<40;j++)bin[i][j]=i?bin[i-1][j-1]+bin[i-1][j]:0;}
  unsigned char col[256];
  if(c==2){ for(uint64_t x=0;x<(1ull<<t);x++){for(int i=0;i<t;i++)col[i]=x>>i&1;check(col);} }
  else { long N=atol(v[2]); rs=strtoull(v[3],0,10)*0x9E3779B97F4A7C15ull|1; for(int i=0;i<20;i++)rnd();
    for(long r=0;r<N;r++){ int bias=rnd()%7+1; for(int i=0;i<t;i++)col[i]=(int)(rnd()%8)<bias; check(col);} }
  printf("n=%d colourings=%ld violations=0 tight interior levels=%ld vertices with s_+<s=%ld\n",n,total,tight,strict);
}
