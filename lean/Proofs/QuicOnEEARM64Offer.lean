import Proofs.QuicOnEEARM64RepeatALPN

namespace Quic.OnEE.ARM64
open Quic.Baseline Quic.OnEE.Registered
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

open Quic.TPRead (Wire)
variable {q : Pending} {mark cur : Address} {payload xs : Wire}

def offerLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+412,4,[(.read,slot p b 8,8)]⟩,
   ⟨b.entry+416,4,[]⟩]

theorem offerScope (e : Loaded l a) : Scoped os.profile a.b (offerLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 412)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,slot os.profile a.b 8,8))
      (show reads os.profile a.b (slot os.profile a.b 8) 8 from .inr (.inr (.inl
        (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _)
          (g.slotInside (i := 8) (by omega) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 416)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem offer (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 412 cur xs q mark)
    (value : wordAt (bytes s.mem) (slot os.profile a.b 8) = (AlpnLibp2p.reference payload).2) :
    ∃ t, Route engine os.profile a.b c ((offerLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t (if AlpnLibp2p.offersLibp2p payload then 420 else 492) cur xs q mark := by
  have g := h.scan
  have f := g.exit
  have fit := e.geometry.slotValid (i := 8) (n := 8) (by omega) (by decide)
  have addr : s.sp+8 = slot os.profile a.b 8 := by rw [f.sp];cases os <;> rfl
  have data : s.mem.read64 (s.sp+8) = (AlpnLibp2p.reference payload).2 := by
    rw [addr,read_word _ _ fit];exact value
  have p0 : s.pc = a.b.entry + 412 := f.pc
  let u := inst412 s
  have r0 := at_inst412 e f.frame f.live p0
    (Quic.StreamAdvance.ARM64.spAligned_of_mod s (by rw [f.sp];exact e.geometry.fp_aligned))
    (Framed.read e f.frame _ _ (by rw [addr];exact .inr (.inr (.inl
      (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _)
        (e.geometry.slotInside (i := 8) (by omega) (by decide)))))))
  have p1 : u.pc = a.b.entry + 416 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst416 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (offerLog os.profile a.b) s (inst416 u) := by
    unfold offerLog
    rw [← addr]
    exact r0.append r1
  have flag : (reg u 0 = 0) ↔ AlpnLibp2p.offersLibp2p payload = false := by
    change s.mem.read64 (s.sp+8) = 0 ↔ _
    rw [data,AlpnLibp2p.reference]
    cases AlpnLibp2p.offersLibp2p payload <;> decide
  have run := Route.block (c := c) path (offerScope e)
  simp only [inst416,flag] at run
  cases eq : AlpnLibp2p.offersLibp2p payload
  · simp only [eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at run ⊢
    have target : u.pc + 76 = a.b.entry + 492 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.flags,g.params⟩,h.input,h.cursor⟩⟩
  · simp only [eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at run ⊢
    have target : u.pc + 4 = a.b.entry + 420 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.flags,g.params⟩,h.input,h.cursor⟩⟩

end Quic.OnEE.ARM64
