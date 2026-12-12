typedef unsigned long long word;
extern word quic_rx_limits(word *, word *, const word *, word *);
static const word cases[][11] = {
    {10ULL,18446744073709551615ULL,50ULL,20ULL,100ULL,30ULL,0ULL,0ULL,30ULL,18446744073709551615ULL,40ULL},
    {30ULL,18446744073709551615ULL,50ULL,40ULL,100ULL,10ULL,0ULL,0ULL,30ULL,18446744073709551615ULL,40ULL},
    {20ULL,18446744073709551615ULL,25ULL,30ULL,35ULL,25ULL,0ULL,0ULL,25ULL,18446744073709551615ULL,35ULL},
    {10ULL,18446744073709551615ULL,20ULL,20ULL,100ULL,21ULL,0ULL,3ULL,10ULL,18446744073709551615ULL,20ULL},
    {10ULL,18446744073709551615ULL,50ULL,90ULL,100ULL,21ULL,0ULL,3ULL,10ULL,18446744073709551615ULL,90ULL},
    {2ULL,18446744073709551615ULL,50ULL,18446744073709551614ULL,18446744073709551615ULL,5ULL,0ULL,3ULL,2ULL,18446744073709551615ULL,18446744073709551614ULL},
    {10ULL,18446744073709551615ULL,50ULL,20ULL,100ULL,30ULL,1ULL,0ULL,30ULL,30ULL,40ULL},
    {30ULL,18446744073709551615ULL,50ULL,40ULL,40ULL,30ULL,2ULL,0ULL,30ULL,30ULL,40ULL},
    {30ULL,30ULL,50ULL,40ULL,100ULL,30ULL,1ULL,0ULL,30ULL,30ULL,40ULL},
    {30ULL,30ULL,50ULL,40ULL,100ULL,28ULL,1ULL,6ULL,30ULL,30ULL,40ULL},
    {30ULL,30ULL,50ULL,40ULL,100ULL,31ULL,0ULL,6ULL,30ULL,30ULL,40ULL},
    {30ULL,18446744073709551615ULL,50ULL,40ULL,100ULL,29ULL,1ULL,6ULL,30ULL,18446744073709551615ULL,40ULL},
    {10ULL,18446744073709551615ULL,50ULL,90ULL,100ULL,30ULL,1ULL,3ULL,10ULL,18446744073709551615ULL,90ULL},
    {0ULL,18446744073709551615ULL,0ULL,0ULL,0ULL,0ULL,1ULL,0ULL,0ULL,0ULL,0ULL},
    {0ULL,18446744073709551615ULL,4611686018427387903ULL,0ULL,4611686018427387903ULL,4611686018427387903ULL,1ULL,0ULL,4611686018427387903ULL,4611686018427387903ULL,4611686018427387903ULL},
    {0ULL,18446744073709551615ULL,18446744073709551615ULL,0ULL,18446744073709551615ULL,4611686018427387904ULL,0ULL,3ULL,0ULL,18446744073709551615ULL,0ULL}
};
static word marker(unsigned i) { return (word)i * 0xdeadbeef2345abc1ULL+0x92a81badULL; }
static int check(const word *v) {
    word stream[46], conn[317], req[4], result[3];
    for(unsigned i=0;i<46;i++) stream[i]=marker(i);
    for(unsigned i=0;i<317;i++) conn[i]=marker(i+100);
    stream[41]=v[0]; stream[42]=v[1]; stream[43]=v[2];
    conn[268]=v[3]; conn[267]=v[4];
    req[0]=13; req[1]=v[5]; req[2]=v[6]; req[3]=19;
    result[0]=31; result[1]=~0ULL; result[2]=47;
    if (quic_rx_limits(stream+1,conn+1,req+1,result+1)!=0) return 1;
    if (result[1]!=v[7] || result[0]!=31 || result[2]!=47) return 2;
    if (req[0]!=13 || req[1]!=v[5] || req[2]!=v[6] || req[3]!=19) return 3;
    for(unsigned i=0;i<46;i++)
        if(stream[i]!=(i==41?v[8]:i==42?v[9]:i==43?v[2]:marker(i))) return 4;
    for(unsigned i=0;i<317;i++)
        if(conn[i]!=(i==267?v[4]:i==268?v[10]:marker(i+100))) return 5;
    return 0;
}
int run(void) {
    for(unsigned i=0;i<16;i++) {
        int r=check(cases[i]); if(r) return r;
    }
    const word n=1ULL<<62, values[6]={0,1,2,n-1,n,~0ULL};
    const word flags[3]={0,1,~0ULL};
    for(unsigned i=0;i<139968;i++) {
        unsigned code=i;
        word v[11];
        for(unsigned k=0;k<6;k++,code/=6) v[k]=values[code%6];
        v[6]=flags[code];
        word end=v[5], extra=end>v[0]?end-v[0]:0;
        v[7]=0;
        if (end>=n) v[7]=3;
        else if (end>v[1] || (v[6] && (end<v[0] || (v[1]!=~0ULL && v[1]!=end)))) v[7]=6;
        else if (end>v[2] || (extra && (v[4]<v[3] || v[4]-v[3]<extra))) v[7]=3;
        v[8]=v[0]+(v[7]?0:extra);
        v[9]=!v[7]&&v[6]?end:v[1];
        v[10]=v[3]+(v[7]?0:extra);
        int r=check(v); if(r) return 10+r;
    }
    return 0;
}
int main(void){return run();}
