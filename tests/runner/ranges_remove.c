typedef unsigned long long word;
extern word quic_ranges_remove(word *,const word *);
static int check(word capacity, word count, word index, word meta) {
    word mem[15], before[15];
    word params[4]={0x14928,index,capacity,0x53828};
    for (unsigned i=0; i<15; ++i)
        before[i]=mem[i]=0x1111111111111111ULL*i+meta;
    before[1]=mem[1]=(meta & ~255ULL)|count;
    int valid=count<=capacity && index<count;
    if (quic_ranges_remove(mem+1,params+1)!=(valid?0:2)) return 1;
    if (params[0]!=0x14928 || params[1]!=index || params[2]!=capacity || params[3]!=0x53828) return 2;
    for (unsigned i=0; i<15; ++i) {
        word expected=before[i];
        if (valid && i==1) expected=before[i]-1;
        if (valid && i>=2+index*2 && i<2+(count-1)*2) expected=before[i+2];
        if (mem[i]!=expected) return 3;
    }
    return 0;
}
int run(void) {
    word tags[]={0,~0ULL,0x3344556677889900ULL,0x8000000000000000ULL};
    for (word cap=4; cap<=6; cap+=2)
        for (word cnt=0; cnt<256; ++cnt)
            for (word ix=0; ix<10; ++ix)
                for (unsigned j=0; j<4; ++j) {
                    word index=ix<8 ? ix : ix==8 ? (1ULL<<63) : ~0ULL;
                    int rc=check(cap,cnt,index,tags[j]);
                    if (rc) return rc;
                }
    return 0;
}
int main(void) { return run(); }
