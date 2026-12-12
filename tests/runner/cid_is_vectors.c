typedef unsigned long long word;
typedef unsigned char byte;
extern word quic_cid_is(const byte *,const word *,const word *,word *);
static word length(unsigned i) {return i<26 ? i : i==26 ? 1ULL<<63 : ~0ULL;}
static int check(word count,word size,unsigned flip,unsigned off) {
    word cid[6]={10,size,0,0,0,11}, n[3]={12,count,13}, out[3]={14,17,15};
    byte data[32],*id=(byte*)(cid+2);
    for(unsigned i=0;i<32;i++) data[i]=(byte)(i*47+19);
    for(unsigned i=0;i<24;i++) id[i]=data[i+off]^(i==flip?0x80:0);
    int same=count==size && count<=20;
    const byte *input=same && count ? data+off : (const byte *)0;
    if(quic_cid_is(input,n+1,cid+1,out+1)) return 1;
    if(out[1]!=(word)(same && flip>=count) || out[0]!=14 || out[2]!=15) return 2;
    if(n[0]!=12 || n[1]!=count || n[2]!=13 || cid[0]!=10 || cid[1]!=size || cid[5]!=11) return 3;
    for(unsigned i=0;i<32;i++) if(data[i]!=(byte)(i*47+19)) return 4;
    for(unsigned i=0;i<24;i++) if(id[i]!=(data[i+off]^(i==flip?0x80:0))) return 5;
    return 0;
}
int run(void) {
    for(unsigned i=0;i<28;i++) for(unsigned j=0;j<28;j++)
        for(unsigned k=0;k<=24;k++) for(unsigned a=0;a<8;a++){
            int rc=check(length(i),length(j),k,a);
            if(rc) return rc;
        }
    return 0;
}
int main(void){return run();}
