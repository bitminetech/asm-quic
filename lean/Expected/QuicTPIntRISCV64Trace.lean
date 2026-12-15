import Expected.QuicTPIntRISCV64Path
import Expected.QuicTPIntRISCV64Bounds
import Expected.QuicTPIntRISCV64LoopTrace
import Expected.QuicTPIntRISCV64NestedTrace

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.SetLossTimer.RFC9002 (Prefix First)

open Quic.Vput.RISCV64 (Observation)

structure PublicEquivalent (p q : CallPlan) : Prop where
  stack : p.originalSP = q.originalSP
  target : p.target = q.target
  id : p.idPointer = q.idPointer
  value : p.input.valuePointer = q.input.valuePointer
  cap : p.capacityPointer = q.capacityPointer
  out : p.input.output = q.input.output
  available : p.input.capacity = q.input.capacity
  idWidth : Quic.Vput.widthClass p.input.id = Quic.Vput.widthClass q.input.id
  valueWidth : Quic.Vput.widthClass p.input.value = Quic.Vput.widthClass q.input.value

def copyTrace (b : Address) (k : Fin 4) (v : CopyMaterial) : List Observation :=
  (List.range (if copyMask v.pointers = 0 then 4 else 3)).map (fun i => .fetch (selectPC b k i)) ++
  (if copyMask v.pointers = 0 then wordLoopEvents b k (copyWordData v) else []) ++
  byteLoopEvents b k (copyByteData v)

def CopyObserved (s : RAMMachine) (b : Address) (k : Fin 4) (v : CopyMaterial) : Prop :=
  CopyEntry s b k v ∧
  (copyMask v.pointers = 0 → ObservedPath executeWordCopy (copySelected s b k v)
    (wordLoopEvents b k (copyWordData v)) (copyWordDone s b k v)) ∧
  ObservedPath executeByteCopy (copyWordDone s b k v) (byteLoopEvents b k (copyByteData v)) (copyDone s b k v)

def stageTrace (b : Address) (k : Fin 3) (r : StagePlan) : List Observation :=
  let sp := r.data.sp
  let w := writerPC b k
  let x := writerResultPC b k
  [.fetch (bridgePC b k)] ++
  (if k = 0 then [.fetch (linkedAddress b 50)] else if k = 1 then [.read (sp+136) 8] else []) ++
  [.fetch (w 0),.write (sp+144) 8,.fetch (w 1),.fetch (w 2),.write (sp+152) 8,
   .fetch (w 3),.write (sp+176) 8,.fetch (w 4),.fetch (w 5),.fetch (w 6),
   .fetch (callPC b (writerCallIndex k))] ++
  (Quic.Vput.RISCV64.observations r.leaf).getD [] ++
  [.fetch (x 0),.fetch (x 1),.read (sp+176) 8,.fetch (x 2),.fetch (x 3),.read (sp+160) 8] ++
  copyTrace b (writerResultStage k) r.material

def prefixTrace (b : Address) (p : CallPlan) : List Observation :=
  [.fetch b] ++ (List.range 13).flatMap (fun i => [.fetch (savePC b i),
    .write (p.input.frame + BitVec.ofNat 64 (8 * i)) 8]) ++
  [.fetch (setupPC b 0),.read p.idPointer 8,.fetch (setupPC b 1),.read p.input.valuePointer 8,
   .fetch (setupPC b 2),.read p.capacityPointer 8,.fetch (setupPC b 3),.fetch (setupPC b 4),
   .fetch (setupPC b 5),.fetch (callPC b 0)]

def finishTrace (b : Address) (v : FinishData) : List Observation :=
  (List.range 4).map (fun i => .fetch (capacityPC b i)) ++
  (if finishShort v then [] else [.fetch (b+284),.write v.output 8,.fetch (b+288)] ++
    copyTrace b 3 v.payload ++ [.fetch (b+336)]) ++
  (List.range 13).flatMap (fun i => [.fetch (restorePC b i),
    .read (v.sp + BitVec.ofNat 64 (8 * i)) 8]) ++
  [.fetch (b+364),.fetch (b+366),.returnTo v.target]

def trace (b : Address) (p : CallPlan) :=
  (prefixTrace b p, Quic.Vlen.RISCV64.observations p.width,
   stageTrace b 0 (p.stage 0),stageTrace b 1 (p.stage 1),stageTrace b 2 (p.stage 2),finishTrace b p.finish)

def Observed (s : RAMMachine) (b : Address) (p : CallPlan) : Prop :=
  CallExecution s b p ∧
  (∀ i : Fin 3, let r := p.stage i
    CopyObserved (stageCopyStart (writerReturn r.leaf) b i r.data r.material)
      b (writerResultStage i) r.material) ∧
  (¬ finishShort p.finish → CopyObserved (publication (stageDone b 2 (p.stage 2)) b p.finish)
    b 3 p.finish.payload)

def TraceExpected : Prop :=
  (∀ s b p, CallGrant s b p → Observed s b p) ∧
  ∀ s t b p q, CallGrant s b p → CallGrant t b q → PublicEquivalent p q →
    trace b p = trace b q ∧ callFuel p = callFuel q

end Quic.TPInt.RISCV64
