import Expected.QuicTPIntRISCV64Trace
import Proofs.QuicTPIntRISCV64First
import Proofs.QuicTPIntRISCV64Bounds
import Proofs.QuicTPIntRISCV64LoopTrace
import Proofs.QuicTPIntRISCV64NestedTrace

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {s t : RAMMachine} {b : Address} {p q : CallPlan}

private theorem copied {k v} (entry : CopyEntry s b k v) : CopyObserved s b k v := by
  refine ⟨entry,?_,loop_trace_equal.1 _ _ _ _ entry.bytes⟩
  intro aligned
  have seen := loop_trace_equal.2 _ _ _ _ (entry.word aligned)
  have count : (copyWordData v).chunks.length = copyWords v := by simp [copyWordData]
  rw [count] at seen
  simp only [copyWordDone,aligned,if_true]
  exact seen

private theorem observeCall (g : CallGrant s b p) : Observed s b p := by
  have run := (bounds_equal s b p (admitCall g)).1
  refine ⟨run,?_,fun enough => copied (g.finish.copy enough)⟩
  intro i
  obtain ⟨_,e⟩ := (admitCall g).stages i
  obtain ⟨_,_,_,_,_,_,stages,_⟩ := run
  obtain ⟨_,_,_,⟨tr,ran⟩,_⟩ := stages i
  exact copied (e.copy _ tr ran)

private theorem sameCopy (b : Address) (k : Fin 4) (v w : CopyMaterial)
    (dst : v.pointers.dst = w.pointers.dst) (src : v.pointers.src = w.pointers.src)
    (n : v.wire.length = w.wire.length) :
    copyTrace b k v = copyTrace b k w ∧ copyFuel v = copyFuel w := by
  have mask : copyMask v.pointers = copyMask w.pointers := by rw [copyMask,copyMask,dst,src]
  have words : copyWords v = copyWords w := by rw [copyWords,copyWords,mask,n]
  have bytes : (copyByteData v).wire.length = (copyByteData w).wire.length := by
    simp only [copyByteData,List.length_drop,n,words]
  have we : wordLoopEvents b k (copyWordData v) = wordLoopEvents b k (copyWordData w) := by
    simp only [wordLoopEvents,wordIterationEvents,wordEvents,wordLoopData,copyWordData,
      List.length_map,List.length_range,words,src,dst,n]
    rfl
  have be : byteLoopEvents b k (copyByteData v) = byteLoopEvents b k (copyByteData w) := by
    simp only [byteLoopEvents,byteIterationEvents,byteEvents,byteLoopData,copyByteData,
      List.length_drop,words,n,src,dst]
    rfl
  simp only [copyTrace,copyFuel,mask,words,bytes,be,we,and_self]

private theorem lengthWord (x : Address) (h : x.toNat < 2^62) :
    Quic.Vput.widthClass (widthWord (UInt64.ofBitVec x) h).toBitVec = 1 := by
  have len := (reference_equal (UInt64.ofBitVec x) (UInt64.ofBitVec x) 0 h h).2.1
  rw [← Quic.Vput.loopBytes_length 0 (Quic.Vput.widthClass (widthWord (UInt64.ofBitVec x) h).toBitVec)]
  have same := congrArg List.length len
  rw [Quic.Vput.encode_loopBytes,Quic.Vput.loopBytes_length] at same
  rw [Quic.Vput.loopBytes_length]
  exact same

private theorem stageLength (g : CallGrant s b p) (i : Fin 3) :
    (p.stage i).material.wire.length = Quic.Vput.widthClass (p.stage i).data.value := by
  obtain ⟨_,e⟩ := (admitCall g).stages i
  rw [e.bytes,stageWire,List.length_map,Quic.Vput.encode_loopBytes,Quic.Vput.loopBytes_length]

private theorem size (g : CallGrant s b p) :
    p.finish.payload.wire.length =
      Quic.Vput.widthClass p.input.id + 1 + Quic.Vput.widthClass p.input.value := by
  rw [g.wire,List.length_map]
  simp only [tpWire,List.length_append,Quic.Vput.encode_loopBytes,Quic.Vput.loopBytes_length,
    lengthWord]

private theorem widthFuel (c : Quic.Vlen.RISCV64.EntryContext) :
    Quic.Vlen.RISCV64.fuel c =
      let n := Quic.Vput.widthClass (Quic.Vlen.RISCV64.value c)
      if n = 1 then 8 else if n = 2 then 10 else if n = 4 then 11 else 12 := by
  unfold Quic.Vlen.RISCV64.fuel Quic.Vput.widthClass
  dsimp only
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

theorem trace_equal : TraceExpected := by
  refine ⟨fun _ _ _ => observeCall,?_⟩
  intro s t b p q g h pub
  have a := admitCall g
  have d := admitCall h
  have sp : p.input.frame = q.input.frame := by rw [g.stackFrame,h.stackFrame,pub.stack]
  have wide (i : Fin 3) : Quic.Vput.widthClass (p.stage i).data.value =
      Quic.Vput.widthClass (q.stage i).data.value := by
    have ks := (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 from by decide) i
    rcases ks with rfl | rfl | rfl
    · rw [g.idStage,h.idStage,pub.idWidth]
    · rw [g.widthStage,h.widthStage,lengthWord,lengthWord]
    · rw [g.valueStage,h.valueStage,pub.valueWidth]
  have lens (i : Fin 3) : (p.stage i).material.wire.length = (q.stage i).material.wire.length := by
    rw [stageLength g,stageLength h,wide]
  have c0 : (p.stage 0).data.cursor = (q.stage 0).data.cursor := by rw [g.firstCursor,h.firstCursor,sp]
  have c1 : (p.stage 1).data.cursor = (q.stage 1).data.cursor := by rw [g.nextCursor,h.nextCursor,c0,lens]
  have cursor (i : Fin 3) : (p.stage i).data.cursor = (q.stage i).data.cursor := by
    have ks := (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 from by decide) i
    rcases ks with rfl | rfl | rfl
    · exact c0
    · exact c1
    · rw [g.thirdCursor,h.thirdCursor,c1,lens]
  have stack (i : Fin 3) : (p.stage i).data.sp = (q.stage i).data.sp := by rw [g.stageSP,h.stageSP,sp]
  have leaves : PublicLeaves p q := by
    constructor
    · refine ⟨g.widthPlace.dest.trans h.widthPlace.dest.symm,?_,?_,?_⟩
      · rw [g.widthPlace.input,h.widthPlace.input,pub.value]
      · rw [g.widthPlace.output,h.widthPlace.output,sp]
      · rw [widthFuel,widthFuel,a.widthPlace.value,d.widthPlace.value,pub.valueWidth]
    · intro i
      obtain ⟨_,u⟩ := g.stages i
      obtain ⟨_,v⟩ := h.stages i
      obtain ⟨_,x⟩ := a.stages i
      obtain ⟨_,y⟩ := d.stages i
      refine ⟨u.leaf.dest.trans v.leaf.dest.symm,?_,?_,?_,u.leaf.resume.trans v.leaf.resume.symm,
        ?_,x.leaf.capacity.trans y.leaf.capacity.symm⟩
      · rw [u.leaf.input,v.leaf.input,stack]
      · rw [u.leaf.capacity,v.leaf.capacity,stack]
      · rw [u.leaf.output,v.leaf.output,stack]
      · rw [x.leaf.value,y.leaf.value,wide]
  obtain ⟨width,writer⟩ := nested_trace_equal _ _ _ _ _ a d leaves
  have stage (i : Fin 3) : stageTrace b i (p.stage i) = stageTrace b i (q.stage i) ∧
      stageFuel i (p.stage i) = stageFuel i (q.stage i) := by
    obtain ⟨_,u⟩ := g.stages i
    obtain ⟨_,v⟩ := h.stages i
    have pair := sameCopy b (writerResultStage i) (p.stage i).material (q.stage i).material
      (by rw [u.dst,v.dst,cursor]) (by rw [u.src,v.src,stack]) (lens i)
    obtain ⟨_,_,_,_,_,size,cap⟩ := leaves.writer i
    have fuel : Quic.Vput.RISCV64.fuel (p.stage i).leaf = Quic.Vput.RISCV64.fuel (q.stage i).leaf := by
      unfold Quic.Vput.RISCV64.fuel Quic.Vput.fits
      dsimp only
      rw [size,cap]
    simp only [stageTrace,stageFuel,stack,writer,pair.1,pair.2,fuel,and_self]
  have n : p.finish.payload.wire.length = q.finish.payload.wire.length := by
    rw [size g,size h,pub.idWidth,pub.valueWidth]
  have cap : p.finish.available = q.finish.available := by rw [g.finishCapacityArg,h.finishCapacityArg,pub.available]
  have out : p.finish.output = q.finish.output := by rw [g.finishOutput,h.finishOutput,pub.out]
  have frame : p.finish.sp = q.finish.sp := by rw [g.finishSP,h.finishSP,sp]
  have target : p.finish.target = q.finish.target := by rw [g.finishTarget,h.finishTarget,pub.target]
  have finalCopy := sameCopy b 3 p.finish.payload q.finish.payload
    (by rw [g.finish.dst,h.finish.dst,out]) (by rw [g.finish.src,h.finish.src,frame]) n
  have short : finishShort p.finish = finishShort q.finish := by unfold finishShort;rw [cap,n]
  have fin : finishTrace b p.finish = finishTrace b q.finish := by
    simp only [finishTrace,short,frame,out,target,finalCopy.1]
  have pre : prefixTrace b p = prefixTrace b q := by
    simp only [prefixTrace,sp,pub.id,pub.value,pub.cap]
  simp only [trace,callFuel,pre,width,fin,short,finalCopy.2,leaves.width.2.2.2,(stage 0).1,(stage 1).1,
    (stage 2).1,(stage 0).2,(stage 1).2,(stage 2).2,and_self]

end Quic.TPInt.RISCV64
