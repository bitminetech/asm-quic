import Proofs.QuicTPReadX86CIDGrant
import Proofs.QuicCidIsX86_64Baseline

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

variable {k : Identity}


theorem CIDArrived.iff_observed (h : CIDArrived a s k cur last wire v q)
    (e : Loaded l a) : cidReturn a s t ↔
      ∃ es, Quic.CidIs.X86_64.observes (os := cidOS os) (cidCall a k) s es t := by
  obtain ⟨_,placed,target,ret⟩ := cidBinding e k
  simp only [cidReturn,h.returning,Quic.CidIs.X86_64.observes,placed,target,ret]

end Quic.TPRead.X86_64
