typedef unsigned long long word;
extern word quic_conn_handle(const word *, const word *, word *);
extern word quic_handle(const word *, const word *, const word *, const word *, word *);
enum { BASE=1480, STRIDE=2520, COUNT=65535, END=BASE+COUNT*STRIDE };
enum { STREAMS=1048576, STREAM_STRIDE=352, HEAP=END+STREAMS*STREAM_STRIDE };
static word state[(HEAP+4096)/8];
static const unsigned generations[] = {0,1,0xffff,0x80000000u,0xffffffffu};
int run(void) {
    state[0]=sizeof state;
    state[912/8]=BASE;
    state[920/8]=COUNT;
    state[928/8]=END;
    state[936/8]=STREAMS;
    state[944/8]=HEAP;
    state[952/8]=4096;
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
    for (unsigned kind=0; kind<2; ++kind) {
        word *table = state + (kind ? 928 : 912)/8;
        word stride = kind ? STREAM_STRIDE : STRIDE;
        unsigned count = kind ? STREAMS : COUNT;
        const unsigned indices[] = {0,1,31,count/2,count-1};
        for (unsigned k=0; k<5; ++k) {
            unsigned i = indices[k];
            word offset = *table + stride*i;
            word *slot = state + offset/8;
            for (unsigned j=0; j<5; ++j) {
                word value = 0x13579bdf00000000ULL | generations[j];
                slot[0]=value;
                word out[3] = {~0ULL,0xabad1deaULL,~0ULL};
                if (quic_handle(state,table,&stride,&offset,out+1)) return 5;
                if (out[1]!=(((word)generations[j]<<32)|i)) return 6;
                if (out[0]!=~0ULL || out[2]!=~0ULL || slot[0]!=value) return 7;
                if (*table!=(kind ? END : BASE) || stride!=(kind ? STREAM_STRIDE : STRIDE)
                    || offset!=*table+stride*i) return 8;
            }
        }
    }
    return 0;
}
int main(void) { return run(); }
