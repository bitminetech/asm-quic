import Proofs.QuicTPReadRISCV64CopyEnd

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}


def alignedLog (b : Buffers) (cur : Address) : List (Observation Trace) :=
  ((tokenAlignLog b ++ copyInvokeLog b).map Observation.step ++
    [.nested .copy (.inr (.inr (copyTrace b cur)))]) ++
    (copyEndLog b ++ resumeLoopLog b).map Observation.step

theorem alignedCount (b : Buffers) (cur : Address) (n : (copyTrace b cur).length ≤ 121) :
    cost charge (alignedLog b cur) ≤ 150 := by
  rw [alignedLog,costAppend,costAppend,costSteps,costSteps]
  have eq : cost charge [.nested .copy (.inr (.inr (copyTrace b cur)))] = (copyTrace b cur).length := by
    simp [cost,charge,decoderCharge,cidCharge]
  rw [eq]
  simp only [tokenAlignLog,tokenSetupLog,tokenSpillLog,tokenTest12Log,copyInvokeLog,
    copyEndLog,resumeLoopLog,List.length_append,List.length_cons,List.length_nil]
  omega

theorem alignedToken (e : Loaded l a) (z : CopyGrant a)
    (h : MarkedAt l a s 630 cur wire q 2) (finish : HasWord s 24 last)
    (seg : Segment a.b (bytes a a.initial) cur last v) (sz : v.length = 16)
    (fresh : 2 ∉ q.seen) (aligned : tokenMask .linuxRV a.b cur = 0)
    (rem : Remaining a.b (bytes a a.initial) last xs) :
    ∃ t, Route engine .linuxRV a.b (readerChildren a) (alignedLog a.b cur) s t ∧
      LoopAt l a t 66 last xs (tokenState q v) ∧ cost charge (alignedLog a.b cur) ≤ 150 := by
  let c := readerChildren a
  obtain ⟨u,r0,mark,dst,src,word,num,out⟩ := tokenAlign e c h finish
  rw [if_neg (fun ne => ne aligned)] at mark
  obtain ⟨y,r1,arrived⟩ := arriveCopy e c mark dst src word num out
  obtain ⟨x,r2,len,loop,kept⟩ := arrived.back e z seg sz aligned fresh
  obtain ⟨w,r3,done,kept'⟩ := copyEnd e c loop kept
  obtain ⟨t,r4,resumed⟩ := resumeLoop e c done kept' rem
  refine ⟨t,?_,resumed,alignedCount _ _ len⟩
  simp only [alignedLog,List.map_append]
  exact ((r0.append r1).append r2).append (r3.append r4)

def tokenLog (b : Buffers) (cur : Address) : List (Observation Trace) :=
  if tokenMask .linuxRV b cur = 0 then alignedLog b cur
  else (unalignedLog b cur).map Observation.step

theorem stageToken (e : Loaded l a) (z : CopyGrant a)
    (h : MarkedAt l a s 630 cur wire q 2) (finish : HasWord s 24 last)
    (seg : Segment a.b (bytes a a.initial) cur last v) (sz : v.length = 16)
    (fresh : 2 ∉ q.seen) (rem : Remaining a.b (bytes a a.initial) last xs) :
    ∃ t, Route engine .linuxRV a.b (readerChildren a) (tokenLog a.b cur) s t ∧
      LoopAt l a t 66 last xs (tokenState q v) ∧ cost charge (tokenLog a.b cur) ≤ 150 := by
  unfold tokenLog
  split
  next aligned =>
    obtain ⟨t,path,loop,bound⟩ := alignedToken e z h finish seg sz fresh aligned rem
    exact ⟨t,path,loop,bound⟩
  next unaligned =>
    obtain ⟨t,path,loop⟩ := unalignedToken e (readerChildren a) h finish seg sz fresh unaligned rem
    exact ⟨t,path,loop,by rw [costSteps,unalignedCount];decide⟩

end Quic.TPRead.RISCV64
