import Proofs.QuicTPReadX86StageWindow
import Proofs.QuicTPReadX86Entry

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

def passLog (k : ReadKind) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (readOffset k + 58),5,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 63),5,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 68),5,[]⟩]

theorem passScope (k : ReadKind) (e : Loaded l a) :
    Scoped os.profile a.b (passLog k a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := (readOffset k + 58))
    (by rw [size os]; cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 63))
    (by rw [size os]; cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 68))
    (by rw [size os]; cases k <;> decide) (by decide) noAccess) ?_
  exact Scoped.empty

variable {origin : Cpu} {k : ReadKind}

def callOffset (k : ReadKind) := readOffset k + 73

structure Caller (a : Invocation os) (k : ReadKind) (origin t : Cpu)
    (cur last : Address) (wire : Wire) : Prop where
  frame : Framed a t
  live : t.ms = none
  pc : t.rip = a.b.entry + BitVec.ofNat 64 (callOffset k)
  sp : t.regs.rsp = a.b.fp os.profile
  input : Quic.Vget.X86_64.input t = a.b.slot os.profile
  capacity : Quic.Vget.X86_64.availablePtr t = arg os.profile a.b 8
  output : Quic.Vget.X86_64.output t = arg os.profile a.b 16
  size : Quic.Vget.X86_64.available t = count wire
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient origin
  kept : Retained origin t
  args : Arguments os.profile a.b (bytes origin.mem) (bytes t.mem) cur last wire
  data : Stores t.mem.read (a.b.slot os.profile) (window wire)

theorem pass (e : Loaded l a) (c : Children Cpu)
    (h : WindowAt a k origin s cur last wire) :
    ∃ t, Route engine os.profile a.b c ((passLog k a.b).map Observation.step) s t ∧
      Caller a k origin t cur last wire := by
  let u := read11 s
  let v := read12 u
  let w := read13 v
  have r0 := readPath11 k e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 63) := by
    change s.rip + 5 = _
    rw [h.pc];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r1 := readPath12 k (s := u) e (h.frame.sameMem rfl) h.live p1
  have p2 : v.rip = a.b.entry + BitVec.ofNat 64 (readOffset k + 68) := by
    change u.rip + 5 = _
    rw [p1];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r2 := readPath13 k (s := v) e (h.frame.sameMem rfl) h.live p2
  have p3 : w.rip = a.b.entry + BitVec.ofNat 64 (callOffset k) := by
    change v.rip + 5 = _
    rw [p2];simp only [callOffset,BitVec.ofNat_add,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (passLog k a.b) s w := by
    have steps := r0.append (r1.append r2)
    simpa [observe,passLog,h.pc,p1,p2] using steps
  have slot : s.regs.rsp + 32 = a.b.slot os.profile := by rw [h.sp];cases os <;> rfl
  have cap : Quic.Vget.X86_64.availablePtr w = arg os.profile a.b 8 := by
    change s.regs.rsp + 40 = _
    rw [arg,← slot]
    change _ = s.regs.rsp + 32 + 8
    rw [BitVec.add_assoc];rfl
  have out : Quic.Vget.X86_64.output w = arg os.profile a.b 16 := by
    change s.regs.rsp + 48 = _
    rw [arg,← slot]
    change _ = s.regs.rsp + 32 + 16
    rw [BitVec.add_assoc];rfl
  refine ⟨w,.block path (passScope k e),h.frame.sameMem rfl,h.live,p3,h.sp,slot,cap,out,?_,h.ambient,?_,h.args,h.data⟩
  · rw [Quic.Vget.X86_64.available,cap,read_word _ _ (e.geometry.argFit (by decide))]
    exact h.args.size
  · intro j hj
    rw [← h.kept j hj]
    simp at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Quic.TPRead.X86_64
