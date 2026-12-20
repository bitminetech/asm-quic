import Proofs.QuicOnClientHelloARM64SessionSites

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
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

open Arm64

def zeroLog (b : Buffers) : List Event :=
  [⟨b.entry+212,4,[]⟩]

theorem zeroScope (e : Loaded l a) : Scoped os.profile a.b (zeroLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 212)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

open Quic.TPRead (Wire)

theorem checkZero (e : Loaded l a) (c : Children Arm64.State) {n : Nat} {xs : Wire}
    (h : SessionLengthAt a s xs 212) (value : reg s 1 = BitVec.ofNat 64 n)
    (bound : n < 256) :
    ∃ t, Route engine os.profile a.b c ((zeroLog a.b).map Observation.step) s t ∧
      SessionLengthAt a t xs (if n = 0 then 216 else 2012) := by
  have eq : BitVec.ofNat 64 n = (0 : Address) ↔ n = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have p0 := h.exit.pc
  have path : Path engine os.profile a.b (zeroLog a.b) s (inst212 s) :=
    at_inst212 e h.exit.frame h.exit.live p0
  have run := Route.block (c := c) path (zeroScope e)
  rw [inst212,value] at run
  by_cases same : n = 0
  · rw [if_pos (eq.mpr same)] at run
    rw [if_pos same]
    have target : s.pc + 4 = a.b.entry + 216 := by
      rw [p0,BitVec.add_assoc];rfl
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,target,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.next⟩
  · rw [if_neg (mt eq.mp same)] at run
    rw [if_neg same]
    have target : s.pc + 1800 = a.b.entry + 2012 := by
      rw [p0,BitVec.add_assoc];rfl
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,target,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.next⟩

end Quic.OnClientHello.ARM64
