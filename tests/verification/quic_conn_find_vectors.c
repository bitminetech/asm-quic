typedef unsigned long long word;
typedef unsigned char byte;
extern word quic_conn_find(const byte *,const word *,const void *, word *);
enum { BASE=1480, STRIDE=2520, COUNT=65535 };
static word node[(BASE+STRIDE*COUNT+16)/8];
static int test(unsigned idx,word n,unsigned mode) {
    word data[3]={7,0,11};
    byte *id=(byte *)(data+1);
    word cid=0x89abcdef12340000ULL|idx;
    word len[3]={4,n,5}, out[3]={1,~0ULL,3};
    word *slot=node+(BASE+STRIDE*idx)/8;
    word stored=cid;
    if(mode>=3) stored^=1ULL<<(8*(mode-1));
    word header=(mode==1?0ULL:1ULL<<32)|0x232452ULL;
    word state=mode==2?5:1;
    if(idx<COUNT){
        slot[0]=header; slot[1]=state; slot[12]=stored;
    }
    for(unsigned i=0;i<8;i++) id[i]=(byte)(cid>>(8*i));
    if(quic_conn_find(n==8?id:(const byte*)0,len+1,node,out+1)) return 1;
    word expect=(idx<COUNT && !mode && n==8)?BASE+STRIDE*idx:0;
    if(out[1]!=expect || out[0]!=1 || out[2]!=3) return 2;
    if(len[0]!=4 || len[1]!=n || len[2]!=5 || node[912/8]!=BASE || node[920/8]!=COUNT) return 3;
    if(idx<COUNT && (slot[0]!=header || slot[1]!=state || slot[12]!=stored)) return 4;
    for(unsigned i=0;i<8;i++) if(id[i]!=(byte)(cid>>(8*i))) return 5;
    if(data[0]!=7 || data[2]!=11) return 6;
    return 0;
}
int run(void){
    node[0]=sizeof node;
    node[912/8]=BASE;
    node[920/8]=COUNT;
    for(unsigned i=0;i<=COUNT;i++)
        for(unsigned mode=0;mode<=8;mode++){
            int rc=test(i,8,mode);
            if(rc) return rc;
        }
    const word lengths[]={0,7,9,~0ULL};
    for(unsigned i=0;i<4;i++) for(unsigned j=0;j<2;j++){
        int rc=test(j,lengths[i],0);
        if(rc) return rc+10;
    }
    return 0;
}
int main(void){return run();}
