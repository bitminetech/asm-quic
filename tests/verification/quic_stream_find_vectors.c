typedef unsigned long long word;
extern word quic_stream_find(const word *, const word *, const word *, word *);
enum { BASE=1480+2520*3, STRIDE=352, COUNT=1048576, END=BASE+COUNT*STRIDE };
static word state[(END+4096)/8];
static word index_of(unsigned p, unsigned t) {
    return (1048575u - 7919u * p - 17u * t) & (COUNT-1);
}
static word id_of(unsigned p, unsigned t) {
    return p==0 ? 0 : p==1 ? 0x3fffffffffffffffULL :
           p==2 ? 0xffffffffffffffffULL : (word)p*64+t;
}
int run(void) {
    word *head=state+(1480+2184)/8;
    state[0]=sizeof state;
    state[912/8]=1480;
    state[920/8]=3;
    state[928/8]=BASE;
    state[936/8]=COUNT;
    state[944/8]=END;
    for (unsigned t=0; t<32; t++) {
        for (unsigned n=0; n<=32; n++) {
            *head=n ? index_of(0,t) : ~0ULL;
            for (unsigned i=0; i<n; i++) {
                word *slot=state+(BASE+STRIDE*index_of(i,t))/8;
                slot[2]=0x12345678;
                slot[3]=i+1==n ? ~0ULL : index_of(i+1,t);
                slot[4]=id_of(i,t);
                slot[5]=0x89abcdef;
            }
            for (unsigned j=0; j<=33; j++) {
                word id=id_of(j,t), out[3]={11,0xdeadc0de,13};
                if (quic_stream_find(state,head,&id,out+1)) return 1;
                if (out[1]!=(j<n ? BASE+STRIDE*index_of(j,t) : ~0ULL)) return 2;
                if (out[0]!=11 || out[2]!=13 || id!=id_of(j,t)) return 3;
                if (*head!=(n ? index_of(0,t) : ~0ULL) || state[928/8]!=BASE) return 4;
                for (unsigned i=0; i<n; i++) {
                    word *slot=state+(BASE+STRIDE*index_of(i,t))/8;
                    if (slot[2]!=0x12345678 || slot[5]!=0x89abcdef || slot[4]!=id_of(i,t)) return 5;
                    if (slot[3]!=(i+1==n ? ~0ULL : index_of(i+1,t))) return 6;
                }
            }
        }
    }
    return 0;
}
int main(void) { return run(); }
