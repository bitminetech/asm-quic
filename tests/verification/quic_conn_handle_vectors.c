typedef unsigned long long word;
extern word quic_conn_handle(const word *, const word *, word *);
enum { BASE=1480, STRIDE=2520, COUNT=65535, END=BASE+COUNT*STRIDE };
static word state[(END+4096)/8];
static const unsigned generations[] = {0,1,0xffff,0x80000000u,0xffffffffu};
int run(void) {
    state[0]=sizeof state;
    state[912/8]=BASE;
    state[920/8]=COUNT;
    state[928/8]=END;
    state[944/8]=END;
    for (unsigned i=0; i<COUNT; ++i) {
        word *slot = state+(BASE+STRIDE*i)/8;
        for (unsigned j=0; j<5; ++j) {
            word value=0xfedcba9800000000ULL | generations[j];
            slot[0]=value;
            slot[1]=~value;
            word out[3]={~0ULL,0xabad1deaULL,~0ULL};
            if (quic_conn_handle(state,slot,out+1)) return 1;
            if (out[1]!=(((word)generations[j]<<32)|i)) return 2;
            if (out[0]!=~0ULL || out[2]!=~0ULL || slot[0]!=value || slot[1]!=~value) return 3;
            if (state[912/8]!=BASE || state[920/8]!=COUNT || state[928/8]!=END) return 4;
        }
    }
    return 0;
}
int main(void) { return run(); }
