import Proofs.QuicTPReadARM64BoundSites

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

def skipUniLog (b : Buffers) : List Event :=
  [⟨b.entry+688,4,[]⟩]

theorem skipUniScope (e : Loaded l a) : Scoped os.profile a.b (skipUniLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 688)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def scaleDelayLog (b : Buffers) : List Event :=
  [⟨b.entry+732,4,[]⟩,
   ⟨b.entry+736,4,[]⟩]

theorem scaleDelayScope (e : Loaded l a) : Scoped os.profile a.b (scaleDelayLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 732)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 736)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem skipUni (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 688 cur wire q) (next : reg s 26 = last) :
    ∃ t, Route engine os.profile a.b c ((skipUniLog a.b).map Observation.step) s t ∧
      LoopAt a t 1068 cur wire q ∧ reg t 26 = last := by
  have step := boundOpStep14 e h.frame h.live h.pc
  have path : Path engine os.profile a.b (skipUniLog a.b) s (boundOp14 s) := by
    exact step
  have target : s.pc + 380 = a.b.entry + 1068 := by
    rw [h.pc];simp only [BitVec.add_assoc];rfl
  rw [boundOp14,target] at path
  exact ⟨_,.block path (skipUniScope e),⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
    h.seen,h.ambient,h.mem⟩,next⟩

theorem scaleDelay (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 732 cur wire q) (next : reg s 26 = last) (val : reg s 1 = (BitVec.ofNat 64 n.val)) :
    ∃ t, Route engine os.profile a.b c ((scaleDelayLog a.b).map Observation.step) s t ∧
      LoopAt a t 740 cur wire q ∧ reg t 26 = last ∧
      reg t 1 = (BitVec.ofNat 64 (n.val * 1000)) := by
  let u := boundOp15 s
  have pc : u.pc = a.b.entry+736 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (scaleDelayLog a.b) s (boundOp16 u) :=
    (boundOpStep15 e h.frame h.live h.pc).append (boundOpStep16 (s := u) e h.frame h.live pc)
  have finish : (boundOp16 u).pc = a.b.entry+740 := by
    change u.pc+4 = _
    rw [pc,BitVec.add_assoc];rfl
  refine ⟨_,.block path (scaleDelayScope e),
    ⟨h.frame,h.live,finish,h.sp,h.conn,h.cursor,h.stop,h.seen,h.ambient,h.mem⟩,next,?_⟩
  change reg s 1 * 1000 = _
  rw [val,BitVec.ofNat_mul];rfl

end Quic.TPRead.ARM64
