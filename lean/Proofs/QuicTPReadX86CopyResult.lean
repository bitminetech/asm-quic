import Proofs.QuicTPReadX86CopyTail

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}


def alignedLog (p : Profile) (b : Buffers) (cur : Address) : List (Observation Trace) :=
  ((tokenAlignLog b ++ copyArgsLog p b ++ copyInvokeLog p b).map Observation.step ++
    [.nested .copy (.inr (.inr (copyTrace p b cur)))]) ++
    (copyEndLog p b ++ tokenJumpLog b ++ resumeLoopLog p b).map Observation.step

theorem alignedCount (p : Profile) (b : Buffers) (cur : Address) :
    cost charge (alignedLog p b cur) ≤ 150 := by
  rw [alignedLog,costAppend,costAppend,costSteps,costSteps]
  have eq : cost charge [.nested .copy (.inr (.inr (copyTrace p b cur)))] = (copyTrace p b cur).length := by
    simp [cost,charge,decoderCharge,cidCharge]
  rw [eq,copyTrace,Quic.Copy.X86_64.callerLength]
  exact of_decide_eq_true rfl

theorem alignedToken (e : Loaded l a) (z : CopyGrant a)
    (h : MarkedAt a s 988 cur wire q 2)
    (finish : wordAt (bytes s.mem) (cell os.profile a.b 24) = last)
    (seg : Segment a.b (bytes a.initial.mem) cur last v) (sz : v.length = 16)
    (fresh : 2 ∉ q.seen) (aligned : tokenMask os.profile a.b cur = 0)
    (rem : Remaining a.b (bytes a.initial.mem) last xs) :
    ∃ t, Route engine os.profile a.b (readerChildren a) (alignedLog os.profile a.b cur) s t ∧
      LoopAt a t 108 last xs (tokenState q v) := by
  let c := readerChildren a
  obtain ⟨u,r0,mark,dst,src,num,word⟩ := tokenAlign e c h finish
  rw [if_neg (fun ne => ne aligned)] at mark
  obtain ⟨w,r1,args⟩ := copyArgs e c mark dst src num word
  obtain ⟨y,r2,arrived⟩ := arriveCopy e c args z.target
  obtain ⟨x,r3,loop,kept⟩ := arrived.back e z seg sz aligned fresh
  obtain ⟨a₁,r4,after,kept'⟩ := copyEnd e c loop kept
  obtain ⟨a₂,r5,done,kept''⟩ := tokenJump e c after kept'
  obtain ⟨t,r6,resumed⟩ := resumeLoop e c done kept'' rem
  refine ⟨t,?_,resumed⟩
  simp only [alignedLog,List.map_append]
  exact (((r0.append r1).append r2).append r3).append ((r4.append r5).append r6)

end Quic.TPRead.X86_64
