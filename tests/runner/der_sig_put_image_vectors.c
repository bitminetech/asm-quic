typedef unsigned long long word;
typedef unsigned char byte;
extern word quic_der_sig_put(const byte*,byte*,word*);
static unsigned seed=918273;
static unsigned nextbyte(void){ seed=seed*1664525U+1013904223U; return seed>>24; }
static unsigned encode(byte *dst,const byte *src){
    unsigned pos=0;
    while(pos<31&&!src[pos])pos++;
    unsigned pad=src[pos]>>7;
    dst[0]=2;
    dst[1]=32-pos+pad;
    if(pad)dst[2]=0;
    for(unsigned i=pos;i<32;i++)dst[2+pad+i-pos]=src[i];
    return 34+pad-pos;
}
static int one(unsigned r,unsigned s,unsigned a,unsigned b,unsigned phase){
    byte input[96] __attribute__((aligned(8))), before[96], expected[112], out[112] __attribute__((aligned(8)));
    byte *src=input+8+(phase&1)*8,*dst=out+8+((phase>>1)&1)*8,*ref=expected+8+((phase>>1)&1)*8;
    for(unsigned i=0;i<96;i++)input[i]=(byte)(121*i+33);
    for(unsigned i=0;i<112;i++)expected[i]=out[i]=(byte)(91*i+27);
    for(unsigned i=0;i<32;i++){
        src[i]=i<r?0:i==r?a:phase==0?255:phase==1?0:nextbyte();
        src[i+32]=i<s?0:i==s?b:phase==0?255:phase==1?0:nextbyte();
    }
    for(unsigned i=0;i<96;i++)before[i]=input[i];
    unsigned n=encode(ref+2,src);
    n+=encode(ref+2+n,src+32);
    ref[0]=0x30;ref[1]=n;
    word count[3]={0xc01d,~0ULL,0xd00d};
    word status=quic_der_sig_put(src,dst,count+1);
    if(status)return 1;
    if(count[1]!=n+2)return 2;
    if(count[0]!=0xc01d||count[2]!=0xd00d)return 3;
    for(unsigned i=0;i<96;i++)if(input[i]!=before[i])return 4;
    for(unsigned i=0;i<112;i++)if(out[i]!=expected[i])return 5;
    return 0;
}
int run(void){
    unsigned heads[]={0,1,2,126,127,128,129,255};
    for(unsigned r=0;r<32;r++)for(unsigned s=0;s<32;s++)
    for(unsigned i=0;i<8;i++)for(unsigned j=0;j<8;j++)for(unsigned phase=0;phase<8;phase++){
        int res=one(r,s,heads[i],heads[j],phase);if(res)return res;
    }
    return 0;
}
#ifdef __APPLE__
int main(void){return run();}
#endif
