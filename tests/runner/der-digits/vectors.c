typedef unsigned long long word;
typedef unsigned char byte;
extern word quic_der_digits(const byte *,const word *,word *);
static int check(const byte *input,unsigned n,unsigned off,word want) {
    _Alignas(8) byte buf[64];
    _Alignas(8) word size[3]={9,n,11},out[3]={12,~want,14};
    for(unsigned i=0;i<64;i++) buf[i]=i>=off && i<off+n?input[i-off]:0xa5;
    if(quic_der_digits(buf+off,size+1,out+1)) return 1;
    if(out[1]!=want || out[0]!=12 || out[2]!=14) return 2;
    if(size[0]!=9 || size[1]!=n || size[2]!=11) return 3;
    for(unsigned i=0;i<64;i++) if(buf[i]!=(i>=off && i<off+n?input[i-off]:0xa5)) return 4;
    return 0;
}
int run(void) {
    byte buf[32];
    for(unsigned i=0;i<65536;i++) {
        buf[0]=i>>8;
        buf[1]=i;
        word want=buf[0]>=48 && buf[0]<=57 && buf[1]>=48 && buf[1]<=57?
            (word)(buf[0]-48)*10+buf[1]-48:~0ULL;
        int v=check(buf,2,8*(1+(i%4)),want);
        if(v) return v;
    }
    for(unsigned i=0;i<10000;i++) {
        for(unsigned q=i,j=4;j>0;j--,q/=10) buf[j-1]=48+q%10;
        int v=check(buf,4,8*(1+(i%4)),i);
        if(v) return v+10;
    }
    static const char *const input[]={"","00","09","2026","9999","18446744073709551616","18446744073709551615","/",":","\xff","12x34","18446744073709551617"};
    static const word want[]={0,0,9,2026,9999,0,~0ULL,~0ULL,~0ULL,~0ULL,~0ULL,1};
    for(unsigned i=0;i<12;i++) {
        unsigned n=0;
        while(input[i][n]) n++;
        for(unsigned j=8;j<=32;j+=8){
            int v=check((const byte*)input[i],n,j,want[i]);
            if(v) return v+20;
        }
    }
    return 0;
}
#ifdef __APPLE__
int main(void) { return run(); }
#endif
