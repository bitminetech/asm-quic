typedef unsigned long long word;
typedef unsigned char byte;
extern word quic_der_int_put(const byte*,byte*,word*);
static unsigned sequence=727751;
static unsigned randbyte(void) { sequence=sequence*1664525U+1013904223U; return sequence>>24; }
static int exercise(unsigned skip,unsigned top,unsigned tail,unsigned delta){
    byte src[56], saved[56], out[64], match[64];
    byte *s=src+8+delta,*d=out+15-delta,*canonical=match+15-delta;
    for(unsigned i=0;i<56;i++)src[i]=(byte)(101*i+17);
    for(unsigned i=0;i<64;i++)match[i]=out[i]=(byte)(47*i+31);
    for(unsigned i=0;i<32;i++)
        s[i]=(i<skip)?0:(i==skip?(byte)top:(byte)(tail==0?0:tail==1?255:tail==2?i*7:randbyte()));
    for(unsigned i=0;i<56;i++)saved[i]=src[i];
    unsigned first=0;
    while(first<31&&s[first]==0)first++;
    unsigned pad=s[first]>>7;
    unsigned written=2+pad+32-first;
    canonical[0]=2;canonical[1]=(byte)(written-2);
    if(pad)canonical[2]=0;
    for(unsigned i=first;i<32;i++)canonical[2+pad+i-first]=s[i];
    word result[3]={71,0xbbbbbULL,97};
    word status=quic_der_int_put(s,d,result+1);
    if(status)return 1;
    if(result[0]!=71||result[1]!=written||result[2]!=97)return 2;
    for(unsigned i=0;i<64;i++)if(out[i]!=match[i])return 3;
    for(unsigned i=0;i<56;i++)if(src[i]!=saved[i])return 4;
    return 0;
}
int run(void){
    for(unsigned skip=0;skip<32;skip++)
        for(unsigned top=0;top<=255;top++)
            for(unsigned tail=0;tail<4;tail++)
                for(unsigned delta=0;delta<8;delta++){
                    int r=exercise(skip,top,tail,delta);
                    if(r)return r;
                }
    return 0;
}
#ifdef __APPLE__
int main(void){return run();}
#endif
