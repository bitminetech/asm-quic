import Proofs.QuicOnClientHelloX86MatchTestSites

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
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
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

def signatureTestLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+2178,5,[(.read,slot p b 8,8)]⟩,
   ⟨b.entry+2183,3,[]⟩,
   ⟨b.entry+2186,6,[]⟩]

theorem signatureTestScope (e : Loaded l a) : Scoped os.profile a.b (signatureTestLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2178)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,slot os.profile a.b 8,8))
      (show reads os.profile a.b (slot os.profile a.b 8) 8 from .inr (.inr (.inl
        (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _)
          (g.slotInside (i := 8) (by omega) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 2183)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2186)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem signatureTest (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 2178 cur xs q mark)
    (value : wordAt (bytes s.mem) (slot os.profile a.b 8) = (SigalgsOk.reference payload).2) :
    ∃ t, Route engine os.profile a.b c ((signatureTestLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t (if SigalgsOk.offersP256 payload then 2192 else 823) cur xs q mark := by
  have g := h.scan
  have f := g.exit
  have fit := e.geometry.slotValid (i := 8) (n := 8) (by omega) (by decide)
  have addr : s.regs.rsp+40 = slot os.profile a.b 8 := by rw [f.sp];cases os <;> rfl
  have data : s.mem.readSize .q (s.regs.rsp+40) = (SigalgsOk.reference payload).2 := by
    rw [addr,read_word _ _ fit];exact value
  have p0 : s.rip = a.b.entry + 2178 := f.pc
  let v := inst2178 s
  let u := inst2183 v
  have r0 := at_inst2178 e f.frame f.live p0
  have pv : v.rip = a.b.entry + 2183 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have rv := at_inst2183 (s := v) e f.frame f.live pv
  have p1 : u.rip = a.b.entry + 2186 := by
    change v.rip+3 = _
    rw [pv,BitVec.add_assoc];rfl
  have r1 := at_inst2186 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (signatureTestLog os.profile a.b) s (inst2186 u) := by
    unfold signatureTestLog
    rw [← addr]
    simpa [observe,Ea.addr,Ea.offset,Size.bytes,Regs.get,p0,pv,p1] using r0.append (rv.append r1)
  have flag : (Cc.e.eval u.flags = true) ↔ SigalgsOk.offersP256 payload = false := by
    change Cc.e.eval (Flags.logic .q (s.mem.readSize .q (s.regs.rsp+40)) s.undefBit.1 s.flags) = true ↔ _
    rw [data,SigalgsOk.reference]
    cases SigalgsOk.offersP256 payload <;> first | exact iff_of_false (by intro h;cases h) (by decide) | exact iff_of_true rfl rfl
  have run := Route.block (c := c) path (signatureTestScope e)
  simp only [inst2186,flag] at run
  cases eq : SigalgsOk.offersP256 payload
  · simp only [eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at run ⊢
    have target : u.rip + 6 + (-1369) = a.b.entry + 823 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+823) = true :=
      (e.executable _ (e.geometry.site (d := 823) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.input,h.cursor⟩⟩
  · simp only [eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at run ⊢
    have target : u.rip + 6 = a.b.entry + 2192 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.input,h.cursor⟩⟩

def alpnTestLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+2260,6,[(.read,slot p b 8,8)]⟩,
   ⟨b.entry+2266,6,[]⟩]

theorem alpnTestScope (e : Loaded l a) : Scoped os.profile a.b (alpnTestLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2260)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,slot os.profile a.b 8,8))
      (show reads os.profile a.b (slot os.profile a.b 8) 8 from .inr (.inr (.inl
        (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _)
          (g.slotInside (i := 8) (by omega) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 2266)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem alpnTest (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 2260 cur xs q mark)
    (value : wordAt (bytes s.mem) (slot os.profile a.b 8) = (AlpnLibp2p.reference payload).2) :
    ∃ t, Route engine os.profile a.b c ((alpnTestLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t (if AlpnLibp2p.offersLibp2p payload then 2272 else 823) cur xs q mark := by
  have g := h.scan
  have f := g.exit
  have fit := e.geometry.slotValid (i := 8) (n := 8) (by omega) (by decide)
  have addr : s.regs.rsp+40 = slot os.profile a.b 8 := by rw [f.sp];cases os <;> rfl
  have data : s.mem.readSize .q (s.regs.rsp+40) = (AlpnLibp2p.reference payload).2 := by
    rw [addr,read_word _ _ fit];exact value
  have p0 : s.rip = a.b.entry + 2260 := f.pc
  let u := inst2260 s
  have r0 := at_inst2260 e f.frame f.live p0
  have p1 : u.rip = a.b.entry + 2266 := by
    change s.rip+6 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst2266 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (alpnTestLog os.profile a.b) s (inst2266 u) := by
    unfold alpnTestLog
    rw [← addr]
    simpa [observe,Ea.addr,Ea.offset,Size.bytes,Regs.get,p0,p1] using r0.append r1
  have flag : (Cc.e.eval u.flags = true) ↔ AlpnLibp2p.offersLibp2p payload = false := by
    change Cc.e.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rsp+40)) 0 s.flags) = true ↔ _
    rw [data,AlpnLibp2p.reference]
    cases AlpnLibp2p.offersLibp2p payload <;> first | exact iff_of_false (by intro h;cases h) (by decide) | exact iff_of_true rfl rfl
  have run := Route.block (c := c) path (alpnTestScope e)
  simp only [inst2266,flag] at run
  cases eq : AlpnLibp2p.offersLibp2p payload
  · simp only [eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at run ⊢
    have target : u.rip + 6 + (-1449) = a.b.entry + 823 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+823) = true :=
      (e.executable _ (e.geometry.site (d := 823) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.input,h.cursor⟩⟩
  · simp only [eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at run ⊢
    have target : u.rip + 6 = a.b.entry + 2272 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.input,h.cursor⟩⟩

end Quic.OnClientHello.X86_64
