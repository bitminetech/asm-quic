import Expected.QuicTPIntX86_64Trace
import Proofs.QuicTPIntX86_64Control
import Proofs.QuicTPIntX86_64Advance

namespace Quic.TPInt.X86_64
open X86

set_option maxHeartbeats 3200000
set_option maxRecDepth 8000

private theorem seeStage {k : Fin 3} (r : StageRun base k s t n)
    (stack : s.regs.rsp = sp) (dest : (bridgeRegs k s).rdi = dst) :
    (∃ o, StageSeen base k sp dst n s t o) ∧ t.regs.rsp = sp ∧ t.regs.rdi = address dst n := by
  obtain ⟨src,es,bridge,entry,same,pre,width,leaf,run,⟨i,_,p,q⟩,frame⟩ := r.addresses
  have d : src.regs.rdi = dst := by rw [entry]; exact dest
  rw [stack] at bridge
  refine ⟨⟨_,src,es,bridge,pre,same.trans stack,d,width,leaf,run,rfl⟩,frame.trans stack,?_⟩
  rw [← d,p,combineAddress,q]

private theorem stageEq {k : Fin 3} (a : StageSeen base k sp dst n s u es)
    (b : StageSeen base k sp dst n t v fs) : es = fs := by
  obtain ⟨i,x,_,p,m,_,h,r,_,e⟩ := a
  obtain ⟨j,y,_,q,l,_,g,w,_,f⟩ := b
  have same := writer_trace_equal base k i j p q (m.trans l.symm) (h.trans g.symm) x y r w
  rw [e,f,same]

theorem trace_equal : TraceExpected := by
  constructor
  · intro base s t wire call
    obtain ⟨p,a,b,z,f,hi,hv,sp,id,val,zsp,cap,out,ret,pre,r0,r1,r2,eq,fin,_⟩ := call.execution
    obtain ⟨w,pro,entry,_,src,dst,stack,_,read,run⟩ := pre.addresses
    have i : (stagedID p hi).length = idSize s := by
      unfold stagedID idSize
      rw [Quic.Vput.encode_loopBytes,Quic.Vput.loopBytes_length,id]
    have v : (stagedValue p hv).length = valueSize s := by
      unfold stagedValue valueSize
      rw [Quic.Vput.encode_loopBytes,Quic.Vput.loopBytes_length,val]
    have l : (stagedValueLength p hv).length = 1 := by
      have ref := Quic.TPInt.reference_equal (UInt64.ofBitVec p.regs.r13)
        (UInt64.ofBitVec p.regs.r12) 0 hi hv
      have e : stagedValueLength p hv = [UInt8.ofNat (stagedValue p hv).length] := ref.2.1
      rw [e]; rfl
    have size : wire.length = wireSize s := by rw [eq,List.length_append,List.length_append,i,l,v]; rfl
    rw [i] at r0
    rw [l] at r1
    rw [v] at r2
    have endRun := fin.addresses
    rw [size] at endRun
    let d := stackBase s+8+32
    obtain ⟨⟨o0,s0⟩,asp,a0⟩ := seeStage r0 sp (dst := d) (congrArg (fun x => x+32) sp)
    obtain ⟨⟨o1,s1⟩,bsp,b0⟩ := seeStage r1 asp (dst := address d (idSize s)) a0
    rw [combineAddress] at b0
    obtain ⟨⟨o2,s2⟩,_⟩ := seeStage r2 bsp (dst := address d (idSize s+1)) b0
    exact ⟨⟨_,Quic.Vlen.X86_64.observations (widthBase base) w,o0,o1,o2,_,_⟩,
      w,p,a,b,z,f,pro,entry,src,dst,stack,read,run,rfl,s0,s1,s2,zsp,cap,out,endRun,ret,rfl,rfl,rfl⟩
  · intro base s t a b x y pub left right
    obtain ⟨i,_,_,_,_,_,_,ei,di,si,pi,mi,_,wi,u0,u1,u2,_,_,_,_,_,px,fx,rx⟩ := left
    obtain ⟨j,_,_,_,_,_,_,ej,dj,sj,pj,mj,_,wj,v0,v1,v2,_,_,_,_,_,py,fy,ry⟩ := right
    have stack : stackBase s = stackBase t := by unfold stackBase; rw [pub.stack]
    have id : idSize s = idSize t := pub.idWidth
    have val : valueSize s = valueSize t := pub.valueWidth
    have size : wireSize s = wireSize t := by unfold wireSize; rw [id,val]
    have pe : Quic.Vlen.X86_64.PublicEquivalent (widthBase base) (widthBase base) i j := by
      refine ⟨rfl,by rw [di,dj,pub.valuePointer],by rw [si,sj,stack],by rw [pi,pj,stack],?_⟩
      rw [widthFuel,widthFuel,mi,mj,pub.valueWidth]
    have w : x.width = y.width := wi.trans
      ((Quic.Vlen.X86_64.equal.publicControlAndAddresses _ _ _ _ ei ej pe).trans wj.symm)
    rw [stack,id] at u0 u1
    rw [stack,id,val] at u2
    have h0 := stageEq u0 v0
    have h1 := stageEq u1 v1
    have h2 := stageEq u2 v2
    have h3 : x.prologue = y.prologue := by
      rw [px,py]
      simp only [prefixEvents,pub.stack,pub.idPointer,pub.valuePointer,pub.capacityPointer,stack]
    have h4 : x.finish = y.finish := by rw [fx,fy,stack,pub.resultPointer,pub.capacity,size]
    have h5 : x.restore = y.restore := by rw [rx,ry,stack,pub.continuation]
    cases x
    cases y
    cases h0
    cases h1
    cases h2
    cases h3
    cases h4
    cases h5
    cases w
    rfl

end Quic.TPInt.X86_64
