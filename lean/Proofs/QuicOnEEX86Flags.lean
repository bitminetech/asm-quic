import Proofs.QuicOnEEX86Gate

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

variable {q : Pending} {mark : Address} {off : Nat}

theorem ScanAt.byteFlags (h : ScanAt a s off q mark) (e : Loaded l a) :
    s.mem.readSize .b s.regs.rsp = indicators q := by
  have pos : s.regs.rsp = cell os.profile a.b 0 := by simp [h.exit.sp,cell]
  have full : s.mem.readSize .q s.regs.rsp = indicators q := by
    rw [pos,read_word _ _ (e.geometry.frameFit (d := 0) (by cases os <;> decide)),h.flags]
  have low : (s.mem.readSize .q s.regs.rsp).setWidth 8 = s.mem.read s.regs.rsp := by
    change (s.mem.readN s.regs.rsp 8).setWidth 8 = _
    rw [Mem.readN]
    simp
  rw [full] at low
  have byte : s.mem.readSize .b s.regs.rsp = (s.mem.read s.regs.rsp).setWidth 64 := by
    simp [Mem.readSize,Mem.readN,Size.bytes]
  rw [byte,← low]
  unfold indicators
  split <;> split <;> decide

def checkProtocolLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+519,4,[(.read,b.fp p,1)]⟩,
   ⟨b.entry+523,2,[]⟩]

theorem checkProtocolScope (e : Loaded l a) : Scoped os.profile a.b (checkProtocolLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 519)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.fp os.profile,1))
      (show reads os.profile a.b (a.b.fp os.profile) 1 from
        .inr (.inr (.inl (by
          have eq : a.b.fp os.profile = cell os.profile a.b 0 := by simp [cell]
          rw [eq]
          exact g.frameRead (d := 0) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 523)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkProtocol (e : Loaded l a) (c : Children Cpu) (h : ScanAt a s 519 q mark) :
    ∃ t, Route engine os.profile a.b c ((checkProtocolLog os.profile a.b).map Observation.step) s t ∧
      ScanAt a t (if q.negotiated then 525 else 555) q mark := by
  have f := h.exit
  have p0 : s.rip = a.b.entry + 519 := f.pc
  have r0 := at_inst519 e f.frame f.live p0
  let u := inst519 s
  have p1 : u.rip = a.b.entry + 523 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst523 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (checkProtocolLog os.profile a.b) s (inst523 u) := by
    simpa [observe,checkProtocolLog,Ea.addr,Ea.offset,Size.bytes,Regs.get,p0,p1,f.sp] using r0.append r1
  have flag : Cc.e.eval u.flags = !q.negotiated := by
    change Cc.e.eval (Flags.logic .b (s.mem.readSize .b s.regs.rsp &&& 1) s.undefBit.1 s.flags) = _
    rw [h.byteFlags e]
    unfold indicators
    cases q.negotiated <;> cases q.params.isSome <;> rfl
  have run := Route.block (c := c) path (checkProtocolScope e)
  rw [inst523,flag] at run
  cases eq : q.negotiated
  · simp only [eq,Bool.not_true,Bool.not_false,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at run ⊢
    have target : u.rip + 2 + 30 = a.b.entry + 555 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+555) = true :=
      (e.executable _ (e.geometry.site (d := 555) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,h.outside,h.deferred,
      h.conn,h.limit,h.work,h.flags,h.direction,h.params⟩
  · simp only [eq,Bool.not_true,Bool.not_false,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at run ⊢
    have target : u.rip + 2 = a.b.entry + 525 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,h.outside,h.deferred,
      h.conn,h.limit,h.work,h.flags,h.direction,h.params⟩

def checkParametersLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+525,4,[(.read,b.fp p,1)]⟩,
   ⟨b.entry+529,2,[]⟩]

theorem checkParametersScope (e : Loaded l a) : Scoped os.profile a.b (checkParametersLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 525)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.fp os.profile,1))
      (show reads os.profile a.b (a.b.fp os.profile) 1 from
        .inr (.inr (.inl (by
          have eq : a.b.fp os.profile = cell os.profile a.b 0 := by simp [cell]
          rw [eq]
          exact g.frameRead (d := 0) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 529)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkParameters (e : Loaded l a) (c : Children Cpu) (h : ScanAt a s 525 q mark) :
    ∃ t, Route engine os.profile a.b c ((checkParametersLog os.profile a.b).map Observation.step) s t ∧
      ScanAt a t (if q.params.isSome then 531 else 562) q mark := by
  have f := h.exit
  have p0 : s.rip = a.b.entry + 525 := f.pc
  have r0 := at_inst525 e f.frame f.live p0
  let u := inst525 s
  have p1 : u.rip = a.b.entry + 529 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst529 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (checkParametersLog os.profile a.b) s (inst529 u) := by
    simpa [observe,checkParametersLog,Ea.addr,Ea.offset,Size.bytes,Regs.get,p0,p1,f.sp] using r0.append r1
  have flag : Cc.e.eval u.flags = !q.params.isSome := by
    change Cc.e.eval (Flags.logic .b (s.mem.readSize .b s.regs.rsp &&& 2) s.undefBit.1 s.flags) = _
    rw [h.byteFlags e]
    unfold indicators
    cases q.negotiated <;> cases q.params.isSome <;> rfl
  have run := Route.block (c := c) path (checkParametersScope e)
  rw [inst529,flag] at run
  cases eq : q.params.isSome
  · simp only [eq,Bool.not_true,Bool.not_false,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at run ⊢
    have target : u.rip + 2 + 31 = a.b.entry + 562 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+562) = true :=
      (e.executable _ (e.geometry.site (d := 562) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,h.outside,h.deferred,
      h.conn,h.limit,h.work,h.flags,h.direction,h.params⟩
  · simp only [eq,Bool.not_true,Bool.not_false,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at run ⊢
    have target : u.rip + 2 = a.b.entry + 531 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,h.outside,h.deferred,
      h.conn,h.limit,h.work,h.flags,h.direction,h.params⟩

end Quic.OnEE.X86_64
