import Proofs.QuicTPReadARM64StageWindow
import Proofs.QuicTPReadARM64Entry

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

def passLog (k : ReadKind) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (readOffset k + 60),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 64),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 68),4,[]⟩]

theorem passScope (k : ReadKind) (e : Loaded l a) :
    Scoped os.profile a.b (passLog k a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := (readOffset k + 60))
    (by rw [size os]; cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 64))
    (by rw [size os]; cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 68))
    (by rw [size os]; cases k <;> decide) (by decide) noAccess) ?_
  exact Scoped.empty

variable {origin : Arm64.State} {k : ReadKind}

def callOffset (k : ReadKind) := readOffset k + 72

structure Caller (a : Invocation os) (k : ReadKind) (origin t : Arm64.State)
    (cur last : Address) (wire : Wire) : Prop where
  frame : Framed a t
  live : t.status = .Running
  pc : t.pc = a.b.entry + BitVec.ofNat 64 (callOffset k)
  sp : t.sp = a.b.fp os.profile
  input : Quic.Vget.ARM64.input t = a.b.slot os.profile
  capacity : Quic.Vget.ARM64.availablePtr t = arg os.profile a.b 8
  output : Quic.Vget.ARM64.output t = arg os.profile a.b 16
  size : Quic.Vget.ARM64.available t = count wire
  ambient : t.vregs = origin.vregs
  kept : Retained origin t
  args : Arguments os.profile a.b (bytes origin.mem) (bytes t.mem) cur last wire
  data : Stores t.mem.read8 (a.b.slot os.profile) (window wire)

theorem pass (e : Loaded l a) (c : Children Arm64.State)
    (h : WindowAt a k origin s cur last wire) :
    ∃ t, Route engine os.profile a.b c ((passLog k a.b).map Observation.step) s t ∧
      Caller a k origin t cur last wire := by
  let u := read10 s
  let v := read11 u
  let w := read12 v
  have r0 := readPath10 k e h.frame h.live h.pc
  have p1 : u.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 64) := by
    change s.pc + 4 = _
    rw [h.pc];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r1 := readPath11 k (s := u) e h.frame h.live p1
  have p2 : v.pc = a.b.entry + BitVec.ofNat 64 (readOffset k + 68) := by
    change u.pc + 4 = _
    rw [p1];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r2 := readPath12 k (s := v) e h.frame h.live p2
  have p3 : w.pc = a.b.entry + BitVec.ofNat 64 (callOffset k) := by
    change v.pc + 4 = _
    rw [p2];simp only [callOffset,BitVec.ofNat_add,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (passLog k a.b) s w := by
    have steps := r0.append (r1.append r2)
    cases k <;> exact steps
  have slot : Quic.Vget.ARM64.input w = a.b.slot os.profile := h.slot
  have cap : Quic.Vget.ARM64.availablePtr w = arg os.profile a.b 8 := by
    change reg s 4 + 8 = _
    rw [h.slot];rfl
  have out : Quic.Vget.ARM64.output w = arg os.profile a.b 16 := by
    change reg s 4 + 16 = _
    rw [h.slot];rfl
  refine ⟨w,.block path (passScope k e),h.frame,h.live,p3,h.sp,slot,cap,out,?_,h.ambient,?_,h.args,h.data⟩
  · rw [Quic.Vget.ARM64.available,cap,read_word _ _ (e.geometry.argFit (by decide))]
    exact h.args.size
  · intro j hj
    rw [← h.kept j hj]
    simp only [w,v,u,read12,read11,read10,RegFile.read,RegFile.write,
      if_neg (show j ≠ 0 by bv_omega),if_neg (show j ≠ 1 by bv_omega),if_neg (show j ≠ 2 by bv_omega)]

end Quic.TPRead.ARM64
