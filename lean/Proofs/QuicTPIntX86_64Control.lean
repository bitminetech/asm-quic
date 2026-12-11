import Expected.QuicTPIntX86_64Control
import Proofs.QuicTPIntX86_64CallPrefix
import Proofs.QuicTPIntX86_64Staging
import Proofs.QuicVlenX86_64

namespace Quic.TPInt.X86_64

open X86

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

private theorem stageDet {base : Val} {stage : Fin 3} {s t t' : Cpu} {n : Nat}
    {pcs pcs' : List Val} (left : StageControl base stage s t n pcs)
    (right : StageControl base stage s t' n pcs') : t = t' ∧ pcs = pcs' := by
  obtain ⟨u,i,r,c,obs,bridge,setup,leaf,copy,loop,lines⟩ := left
  obtain ⟨v,j,q,d,obs',bridge',setup',leaf',copy',loop',lines'⟩ := right
  cases bridge.unique bridge'
  cases setup.unique setup'
  have same := Prod.mk.inj (Option.some.inj (leaf.symm.trans leaf'))
  cases same.1
  cases same.2
  cases copy.unique copy'
  exact ⟨loop.unique loop',lines.trans lines'.symm⟩

private theorem widthFuel (s : Cpu) :
    Quic.Vlen.X86_64.fuel s =
      let n := Quic.Vput.widthClass (s.mem.readSize .q s.regs.rdi)
      if n = 1 then 7 else if n = 2 then 10 else if n = 4 then 13 else 14 := by
  let v := (s.mem.readSize .q s.regs.rdi).toNat
  by_cases one : v < 64 <;> by_cases two : v < 16384 <;> by_cases four : v < 1073741824 <;>
    simp [Quic.Vlen.X86_64.fuel,Quic.Vput.widthClass,show (s.mem.readSize .q s.regs.rdi).toNat = v from rfl,
      one,two,four]

private theorem widthLoaded {base : Val} {s i : Cpu} (e : CallEntry base s)
    (run : Fetched base s (prefixPCs base) i) :
    i.regs.rdi = s.regs.rsi ∧ i.regs.rsi = widthPointer s ∧ i.regs.rsp = stackBase s ∧
    i.mem.readSize .q i.regs.rdi = s.mem.readSize .q s.regs.rsi := by
  obtain ⟨a,x,_,_,mem,sp,source,dest,_,_,_,_,_⟩ := prefix_equal base s e.width.wrapper
  cases run.unique x
  refine ⟨source,dest,sp,?_⟩
  rw [source,mem]
  apply Mem.readN_congr
  intro j hj
  change j < 8 at hj
  change ((writeWords s.mem (saves s)).writeSize .q (stackBase s) (address base 39)).read
    (address s.regs.rsi j) = s.mem.read (address s.regs.rsi j)
  exact (writeOutside _ _ _ _ 8 (fun k hk => e.width.wrapper.valueStack j hj k (by omega))).trans
    (foldOutside _ _ _ (fun k hk => savesInside s k hk s.regs.rsi 8 e.width.wrapper.valueStack j hj))

private theorem widthControl {base : Val} {s t i j p q : Cpu} {ps pt : List Val}
    (es : CallEntry base s) (et : CallEntry base t) (pub : PublicEquivalent s t)
    (startS : Fetched base s (prefixPCs base) i) (startT : Fetched base t (prefixPCs base) j)
    (runS : widthRun (widthBase base) (Quic.Vlen.X86_64.fuel i) i = some (p,ps))
    (runT : widthRun (widthBase base) (Quic.Vlen.X86_64.fuel j) j = some (q,pt)) : ps = pt := by
  obtain ⟨i',_,initS,preS,mapS,_⟩ := through_width_equal base s es.width
  obtain ⟨j',_,initT,preT,mapT,_⟩ := through_width_equal base t et.width
  cases startS.unique initS
  cases startT.unique initT
  obtain ⟨srcS,outS,spS,valueS⟩ := widthLoaded es startS
  obtain ⟨srcT,outT,spT,valueT⟩ := widthLoaded et startT
  have eqStack : stackBase s = stackBase t := by unfold stackBase; rw [pub.stack]
  have eqOut : widthPointer s = widthPointer t := by unfold widthPointer; rw [eqStack]
  have eqFuel : Quic.Vlen.X86_64.fuel i = Quic.Vlen.X86_64.fuel j := by
    rw [widthFuel,widthFuel,valueS,valueT,pub.valueWidth]
  have observed := Quic.Vlen.X86_64.equal.publicControlAndAddresses _ _ _ _ preS preT
    ⟨rfl,srcS.trans (pub.valuePointer.trans srcT.symm),outS.trans (eqOut.trans outT.symm),
      spS.trans (eqStack.trans spT.symm),eqFuel⟩
  rw [width_fetch_equal _ _ preS mapS] at runS
  rw [width_fetch_equal _ _ preT mapT] at runT
  exact (Prod.mk.inj (Option.some.inj runS)).2.symm.trans
    ((congrArg Prod.fst observed).trans (Prod.mk.inj (Option.some.inj runT)).2)

structure ControlFlow (base : Val) (s p a b z : Cpu) (e : CallEntry base s)
    (hi : p.regs.r13.toNat < 2^62) (hv : p.regs.r12.toNat < 2^62)
    (c0 c1 c2 : List Val) : Prop where
  flow : StagingFlow base p a b hv
  stack : p.regs.rsp = stackBase s+8
  idVal : p.regs.r13 = s.mem.readSize .q s.regs.rdi
  intVal : p.regs.r12 = s.mem.readSize .q s.regs.rsi
  capacity : z.regs.r14 = s.mem.readSize .q s.regs.rdx
  observed : ∃ x y k,
    StagedObserved base 0 p a (stagedID p hi).length x c0 ∧
    StagedObserved base 1 a b (stagedValueLength p hv).length y c1 ∧
    StagedObserved base 2 b z (stagedValue p hv).length k c2

private theorem stagingFacts {base : Val} {s i p a b z : Cpu} {w c0 c1 c2 : List Val}
    (e : CallEntry base s) (hi : p.regs.r13.toNat < 2^62) (hv : p.regs.r12.toNat < 2^62)
    (init : Fetched base s (prefixPCs base) i)
    (width : widthRun (widthBase base) (Quic.Vlen.X86_64.fuel i) i = some (p,w))
    (r0 : StageControl base 0 p a (stagedID p hi).length c0)
    (r1 : StageControl base 1 a b (stagedValueLength p hv).length c1)
    (r2 : StageControl base 2 b z (stagedValue p hv).length c2) :
    ControlFlow base s p a b z e hi hv c0 c1 c2 := by
  obtain ⟨p',pref,pPC,live,df,sp,mem,id,val,cap,out,code,writer,slot,frame⟩ := call_prefix_equal base s e
  obtain ⟨i',w',init',_,ran'⟩ := pref.steps
  cases init.unique init'
  have equal := Prod.mk.inj (Option.some.inj (width.symm.trans ran'))
  cases equal.1
  have map : StageMap base p.regs.rsp := sp.symm ▸ e.staging
  have widthValue : p.mem.readSize .q (p.regs.rsp+56) =
      (Quic.TPInt.widthWord (UInt64.ofBitVec p.regs.r12) hv).toBitVec := by
    refine slot.trans ?_
    have eqWidth (x y : Val) (h : x = y) (hx : x.toNat < 2^62) (hy : y.toNat < 2^62) :
        (Quic.TPInt.widthWord (UInt64.ofBitVec x) hx).toBitVec =
          (Quic.TPInt.widthWord (UInt64.ofBitVec y) hy).toBitVec := by
      subst y
      rfl
    exact eqWidth _ _ val.symm e.width.valueBound hv
  obtain ⟨a',b',z',sa,sb,sz,_,_,_,_,_,capacity,_,_,_,_,flow⟩ :=
    staging_flow_equal base p hi hv map pPC live df code writer widthValue
  obtain ⟨x,pc0,obs0,control0⟩ := stage_trace_equal.1 _ _ _ _ _ sa
  obtain ⟨y,pc1,obs1,control1⟩ := stage_trace_equal.1 _ _ _ _ _ sb
  obtain ⟨k,pc2,obs2,control2⟩ := stage_trace_equal.1 _ _ _ _ _ sz
  have same0 := stageDet r0 control0
  cases same0.1
  have same1 := stageDet r1 control1
  cases same1.1
  have same2 := stageDet r2 control2
  cases same2.1
  exact ⟨flow,sp,id,val,capacity.trans cap,x,y,k,same0.2 ▸ obs0,same1.2 ▸ obs1,same2.2 ▸ obs2⟩

private theorem encodeLength (v : Val) (h : v.toNat < 2^62) :
    (Quic.Vput.encode (UInt64.ofBitVec v) h).length = Quic.Vput.widthClass v := by
  rw [Quic.Vput.encode_loopBytes,Quic.Vput.loopBytes_length]

private theorem widthWordEq (x y : Val) (hx : x.toNat < 2^62) (hy : y.toNat < 2^62)
    (w : Quic.Vput.widthClass x = Quic.Vput.widthClass y) :
    (Quic.TPInt.widthWord (UInt64.ofBitVec x) hx).toBitVec =
      (Quic.TPInt.widthWord (UInt64.ofBitVec y) hy).toBitVec := by
  have xw := Quic.Vput.width_eq (UInt64.ofBitVec x) hx
  have yw := Quic.Vput.width_eq (UInt64.ofBitVec y) hy
  unfold Quic.TPInt.widthWord
  exact congrArg (fun n => (UInt64.ofNat n).toBitVec) (xw.symm.trans (w.trans yw))

private theorem finishPCs {base : Val} {s t out out' : Cpu} {n : Nat} {a b : List Val}
    (capacity : s.regs.r14 = t.regs.r14) (left : FinishControl base s out n a)
    (right : FinishControl base t out' n b) : a = b := by
  obtain ⟨_,_,ha⟩ := left
  obtain ⟨_,_,hb⟩ := right
  rw [← capacity] at hb
  split at ha
  · rename_i short
    rw [if_pos short] at hb
    exact ha.2.trans hb.2.symm
  · rename_i room
    rw [if_neg room] at hb
    obtain ⟨_,_,_,_,_,ea⟩ := ha
    obtain ⟨_,_,_,_,_,eb⟩ := hb
    exact ea.trans eb.symm

theorem control_equal : ControlExpected := by
  intro base s t es et pub a b ps pt runS runT
  obtain ⟨i,p,p1,p2,z,f,w,c0,c1,c2,fin,hi,hv,init,width,r0,r1,r2,wire,last,close,lines⟩ := runS
  obtain ⟨j,q,q1,q2,z',f',w',d0,d1,d2,fin',hi',hv',init',width',r0',r1',r2',wire',last',close',lines'⟩ := runT
  have wEq := widthControl es et pub init init' width width'
  have sFlow := stagingFacts es hi hv init width r0 r1 r2
  have tFlow := stagingFacts et hi' hv' init' width' r0' r1' r2'
  have spEq : p.regs.rsp = q.regs.rsp := by
    rw [sFlow.stack,tFlow.stack,stackBase,stackBase,pub.stack]
  have idWidth : Quic.Vput.widthClass p.regs.r13 = Quic.Vput.widthClass q.regs.r13 := by
    rw [sFlow.idVal,tFlow.idVal,pub.idWidth]
  have valWidth : Quic.Vput.widthClass p.regs.r12 = Quic.Vput.widthClass q.regs.r12 := by
    rw [sFlow.intVal,tFlow.intVal,pub.valueWidth]
  have lenValue := widthWordEq p.regs.r12 q.regs.r12 hv hv' valWidth
  have n0 : (stagedID p hi).length = (stagedID q hi').length := by
    unfold stagedID
    rw [encodeLength,encodeLength,idWidth]
  have n1 : (stagedValueLength p hv).length = (stagedValueLength q hv').length := by
    unfold stagedValueLength
    rw [show Quic.Vput.encode (Quic.TPInt.widthWord (UInt64.ofBitVec p.regs.r12) hv)
       (Quic.TPInt.widthWord_valid (UInt64.ofBitVec p.regs.r12) hv) =
       Quic.Vput.encode (Quic.TPInt.widthWord (UInt64.ofBitVec q.regs.r12) hv')
       (Quic.TPInt.widthWord_valid (UInt64.ofBitVec q.regs.r12) hv') from ?_]
    have same (x y : UInt64) (hx : x.toNat < 2^62) (hy : y.toNat < 2^62) (h : x.toBitVec = y.toBitVec) :
        Quic.Vput.encode x hx = Quic.Vput.encode y hy := by
      cases x
      cases y
      cases h
      rfl
    exact same _ _ _ _ lenValue
  have n2 : (stagedValue p hv).length = (stagedValue q hv').length := by
    unfold stagedValue
    rw [encodeLength,encodeLength,valWidth]
  obtain ⟨x,y,k,o0,o1,o2⟩ := sFlow.observed
  obtain ⟨x',y',k',o0',o1',o2'⟩ := tFlow.observed
  have eq0 := (stage_trace_equal.2 _ _ _ _ _ _ _ sFlow.flow.first tFlow.flow.first spEq idWidth
    x x' c0 d0 o0 (n0.symm ▸ o0')).2
  have stack1 := sFlow.flow.secondStack.trans (spEq.trans tFlow.flow.secondStack.symm)
  have width1 : Quic.Vput.widthClass (bridgeRegs 1 p1).rsi = Quic.Vput.widthClass (bridgeRegs 1 q1).rsi := by
    rw [sFlow.flow.secondValue,tFlow.flow.secondValue,lenValue]
  have eq1 := (stage_trace_equal.2 _ _ _ _ _ _ _ sFlow.flow.second tFlow.flow.second stack1 width1
    y y' c1 d1 o1 (n1.symm ▸ o1')).2
  have stack2 := sFlow.flow.thirdStack.trans (spEq.trans tFlow.flow.thirdStack.symm)
  have width2 : Quic.Vput.widthClass (bridgeRegs 2 p2).rsi = Quic.Vput.widthClass (bridgeRegs 2 q2).rsi := by
    rw [sFlow.flow.thirdValue,tFlow.flow.thirdValue,valWidth]
  have eq2 := (stage_trace_equal.2 _ _ _ _ _ _ _ sFlow.flow.third tFlow.flow.third stack2 width2
    k k' c2 d2 o2 (n2.symm ▸ o2')).2
  have len : (expectedWire s es).length = (expectedWire t et).length := by
    rw [wire,wire']
    simp only [List.length_append,n0,n1,n2]
  have capEq := sFlow.capacity.trans (pub.capacity.trans tFlow.capacity.symm)
  have endEq := finishPCs capEq last (len.symm ▸ last')
  rw [lines,lines',wEq,eq0,eq1,eq2,endEq]

end Quic.TPInt.X86_64
