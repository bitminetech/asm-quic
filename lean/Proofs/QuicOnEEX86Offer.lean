import Proofs.QuicOnEEX86RepeatALPN

namespace Quic.OnEE.X86_64
open X86
open Quic.Baseline Quic.OnEE.Registered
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

open Quic.TPRead (Wire)
variable {q : Pending} {mark cur : Address} {payload xs : Wire}

def offerLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+457,6,[(.read,slot p b 8,8)]⟩,
   ⟨b.entry+463,2,[]⟩]

theorem offerScope (e : Loaded l a) : Scoped os.profile a.b (offerLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 457)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,slot os.profile a.b 8,8))
      (show reads os.profile a.b (slot os.profile a.b 8) 8 from .inr (.inr (.inl
        (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _)
          (g.slotInside (i := 8) (by omega) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 463)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem offer (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 457 cur xs q mark)
    (value : wordAt (bytes s.mem) (slot os.profile a.b 8) = (AlpnLibp2p.reference payload).2) :
    ∃ t, Route engine os.profile a.b c ((offerLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t (if AlpnLibp2p.offersLibp2p payload then 465 else 555) cur xs q mark := by
  have g := h.scan
  have f := g.exit
  have fit := e.geometry.slotValid (i := 8) (n := 8) (by omega) (by decide)
  have addr : s.regs.rsp+40 = slot os.profile a.b 8 := by rw [f.sp];cases os <;> rfl
  have data : s.mem.readSize .q (s.regs.rsp+40) = (AlpnLibp2p.reference payload).2 := by
    rw [addr,read_word _ _ fit];exact value
  have p0 : s.rip = a.b.entry + 457 := f.pc
  let u := inst457 s
  have r0 := at_inst457 e f.frame f.live p0
  have p1 : u.rip = a.b.entry + 463 := by
    change s.rip+6 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst463 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (offerLog os.profile a.b) s (inst463 u) := by
    unfold offerLog
    rw [← addr]
    simpa [observe,Ea.addr,Ea.offset,Size.bytes,Regs.get,p0,p1] using r0.append r1
  have flag : (Cc.e.eval u.flags = true) ↔ AlpnLibp2p.offersLibp2p payload = false := by
    change Cc.e.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rsp+40)) 0 s.flags) = true ↔ _
    rw [data,AlpnLibp2p.reference]
    cases AlpnLibp2p.offersLibp2p payload <;> first | exact iff_of_false (by intro h;cases h) (by decide) | exact iff_of_true rfl rfl
  have run := Route.block (c := c) path (offerScope e)
  simp only [inst463,flag] at run
  cases eq : AlpnLibp2p.offersLibp2p payload
  · simp only [eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at run ⊢
    have target : u.rip + 2 + 90 = a.b.entry + 555 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+555) = true :=
      (e.executable _ (e.geometry.site (d := 555) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.flags,g.direction,g.params⟩,h.input,h.cursor⟩⟩
  · simp only [eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at run ⊢
    have target : u.rip + 2 = a.b.entry + 465 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.flags,g.direction,g.params⟩,h.input,h.cursor⟩⟩

end Quic.OnEE.X86_64
