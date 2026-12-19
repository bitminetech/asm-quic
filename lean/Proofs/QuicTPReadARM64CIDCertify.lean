import Proofs.QuicTPReadARM64CIDGrant
import Proofs.QuicCidIsARM64Baseline

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}


theorem CIDArrived.iff_observed (h : CIDArrived a s k cur last wire v q)
    (e : Loaded l a) : cidReturn a s t ↔
      ∃ es, Quic.CidIs.ARM64.observes (os := cidOS os) (cidCall a k) s es t := by
  obtain ⟨_,placed,target,ret⟩ := cidBinding e k
  simp only [cidReturn,h.returning,Quic.CidIs.ARM64.observes,placed,target,ret]
  constructor
  · rintro ⟨xs,run,back,apart⟩
    refine ⟨_,xs,run,rfl,back,?_⟩
    intro event member
    obtain ⟨u,present,rfl⟩ := List.mem_map.mp member
    exact apart u present
  · rintro ⟨_,xs,run,rfl,back,apart⟩
    exact ⟨xs,run,back,fun u present =>
      apart _ (List.mem_map.mpr ⟨u,present,rfl⟩)⟩

end Quic.TPRead.ARM64
