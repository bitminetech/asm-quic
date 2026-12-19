import Proofs.QuicTPReadX86CopyResult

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


def tokenLog (p : Profile) (b : Buffers) (cur : Address) : List (Observation Trace) :=
  if tokenMask p b cur = 0 then alignedLog p b cur
  else (unalignedLog p b cur).map Observation.step

theorem stageToken (e : Loaded l a) (z : CopyGrant a)
    (h : MarkedAt a s 988 cur wire q 2) (finish : wordAt (bytes s.mem) (cell os.profile a.b 24) = last)
    (seg : Segment a.b (bytes a.initial.mem) cur last v) (sz : v.length = 16)
    (fresh : 2 ∉ q.seen) (rem : Remaining a.b (bytes a.initial.mem) last xs) :
    ∃ t, Route engine os.profile a.b (readerChildren a) (tokenLog os.profile a.b cur) s t ∧
      LoopAt a t 108 last xs (tokenState q v) ∧ cost charge (tokenLog os.profile a.b cur) ≤ 150 := by
  unfold tokenLog
  split
  next aligned =>
    obtain ⟨t,path,loop⟩ := alignedToken e z h finish seg sz fresh aligned rem
    exact ⟨t,path,loop,alignedCount _ _ _⟩
  next unaligned =>
    obtain ⟨t,path,loop⟩ := unalignedToken e (readerChildren a) h finish seg sz fresh unaligned rem
    exact ⟨t,path,loop,by rw [costSteps,unalignedCount];decide⟩

end Quic.TPRead.X86_64
