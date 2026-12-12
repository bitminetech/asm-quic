typedef unsigned long long word;
extern word quic_layout(const word *,const word *,word *);
static word cfg[24];
static const word special[]={0,1,2,3,15,16,31,32,191,192,193,65535,65536,65537,1048576,1048577,(1ULL<<23)-1,1ULL<<23,(1ULL<<40)-1,1ULL<<40,(1ULL<<40)+1,(1ULL<<60)-1,1ULL<<60,1ULL<<63,~0ULL};
static int check(word ce, word oe){
    word before[24], ext[2]={ce,oe},out[6]={11,12,13,14,15,16};
    for(unsigned i=0;i<24;i++) before[i]=cfg[i];
    word limit=1ULL<<40;
    int valid=ce>=192 && cfg[0]>=192 && cfg[1]==1 && (cfg[2]==1 || cfg[2]==2) &&
        cfg[7]>0 && cfg[7]<65536 && cfg[8]>0 && cfg[8]<=1048576 &&
        cfg[9]>=65536 && cfg[9]<=limit && !(cfg[9]&(cfg[9]-1)) &&
        cfg[10]<limit && cfg[11]>0 && cfg[11]<limit && cfg[12]<limit &&
        cfg[13]<(1ULL<<60) && cfg[14]<(1ULL<<60) && cfg[15]<(1ULL<<60) &&
        cfg[16]>0 && cfg[17]<2 && cfg[18]>=16 && cfg[18]<=65536 && cfg[23]<(1ULL<<23);
    word status=oe<32?1:valid?0:6;
    if(quic_layout(cfg,ext,out+1)!=status) return 1;
    if(out[0]!=11 || out[5]!=16 || ext[0]!=ce || ext[1]!=oe) return 2;
    for(unsigned i=0;i<24;i++) if(before[i]!=cfg[i]) return 3;
    if(status){
        for(unsigned i=1;i<=4;i++) if(out[i]!=11+i) return 4;
    }else{
        word stream=1480+cfg[7]*2520;
        word heap=(stream+cfg[8]*352+63)&~63ULL;
        if(out[1]!=heap+cfg[9] || out[2]!=1480 || out[3]!=stream || out[4]!=heap) return 5;
    }
    return 0;
}
int run(void){
    for(unsigned m=0;m<2;m++){
        cfg[0]=192; cfg[1]=1; cfg[2]=1+m;
        cfg[7]=m?65535:1; cfg[8]=m?1048576:1; cfg[9]=m?1ULL<<40:65536;
        cfg[10]=cfg[12]=m?(1ULL<<40)-1:0;
        cfg[11]=m?(1ULL<<40)-1:1;
        cfg[13]=cfg[14]=cfg[15]=m?(1ULL<<60)-1:0;
        cfg[16]=m?~0ULL:1; cfg[17]=m; cfg[18]=m?65536:16; cfg[23]=m?(1ULL<<23)-1:0;
        for(unsigned i=0;i<24;i++){
            word old=cfg[i];
            for(unsigned j=0;j<sizeof special/sizeof *special;j++){
                cfg[i]=special[j];
                int rc=check(192,32);
                if(rc) return rc;
            }
            cfg[i]=old;
        }
        for(unsigned i=0;i<=192;i++) for(unsigned j=0;j<=32;j++){
            int rc=check(i,j);
            if(rc) return 10+rc;
        }
    }
    return 0;
}
int main(void){return run();}
