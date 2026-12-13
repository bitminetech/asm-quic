typedef unsigned long long word;
typedef unsigned char byte;
extern word quic_on_vn(const byte *, word *, const word *);
enum { words=0x9d8/8, sentinel=3, total=words+2*sentinel };
static volatile word arena[total], expected[total];
enum { max_length = 65535, padding = 16 };
static _Alignas(8) volatile byte wire[max_length + padding], original[max_length + padding];
static int check(unsigned n, unsigned align, unsigned form, word role, word state, word flags) {
    const unsigned checked = n + padding;
    word extent[2] = {n, align};
    for (unsigned i=0; i<checked; ++i) {
        original[i]=wire[i]=0xa7;
    }
    for (unsigned i=0; i<n; ++i) wire[i+align]=(i%4==3 ? 2 : 0);
    if (n>=4 && form>=1 && form<=3) {
        unsigned idx = form==1 ? 0 : form==2 ? (n/4-1) : (n/4)/2;
        wire[align+4*idx+3]=1;
    }
    if (form==4 || form==5) for (unsigned i=0;i<n;i++)
        wire[align+i] = form==4 ? ((i%4)==0) : 0x0a;
    for (unsigned i=0;i<checked;i++)original[i]=wire[i];
    for(unsigned i=0;i<total;++i) arena[i]=0x63686b0000000000ULL+i*0x1000000001ULL;
    volatile word *c=arena+sentinel;
    c[1]=state; c[2]=role; c[9]=flags;
    for(unsigned i=0;i<total;++i)expected[i]=arena[i];
    if (!role && state==1 && !(flags&0x1800) && n && n%4==0 && !(form>=1 && form<=3)) {
        volatile word *out=expected+sentinel;
        out[1]=4; out[9]=(flags|4)&~512ULL;
        out[10]=0; out[11]=7; out[0x8f8/8]=0; out[0x900/8]=~0ULL;
        out[0x920/8]=0; out[0x928/8]=~0ULL;
    }
    if(quic_on_vn((const byte *)wire,(word *)c,extent)!=0)return 1;
    if(extent[0]!=n || extent[1]!=align)return 2;
    for(unsigned i=0;i<total;++i)if(expected[i]!=arena[i])return 3;
    for(unsigned i=0;i<checked;++i)if(wire[i]!=original[i])return 4;
    return 0;
}
int run(void) {
    static const unsigned large_lengths[] = {65524, 65528, 65532, 65535};
    for (unsigned i=0; i<129+sizeof(large_lengths)/sizeof(*large_lengths); ++i) {
    unsigned n = i<129 ? i : large_lengths[i-129];
    for (unsigned a=0;a<8;a++)
    for (unsigned f=0;f<6;f++) for (unsigned k=0;k<8;k++) {
        word flags= k==1 ? 0xffffffffffffe7ffULL : k==2 ? 0x800 : k==3 ? 0x1000 : k==4 ? 0x1800 : 0;
        int result=check(n,a,f,k==5,k==6 ? 4 : k==7 ? 0 : 1,flags);
        if(result)return result;
    }
    }
    return 0;
}
#ifdef __APPLE__
int main(void) { return run(); }
#endif
