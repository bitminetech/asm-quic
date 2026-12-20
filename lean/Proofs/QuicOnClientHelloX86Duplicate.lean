import Proofs.QuicOnClientHelloX86MarkSites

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

theorem ScanAt.byteFlags {off : Nat} (h : ScanAt a s off q mark) (e : Loaded l a) :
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
  exact lowFlags q

def duplicateLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+2282,4,[(.read,b.fp p,1)]⟩,
   ⟨b.entry+2286,6,[]⟩]

theorem duplicateScope (e : Loaded l a) : Scoped os.profile a.b (duplicateLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2282)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.fp os.profile,1))
      (show reads os.profile a.b (a.b.fp os.profile) 1 from
        .inr (.inr (.inl (by
          have eq : a.b.fp os.profile = cell os.profile a.b 0 := by simp [cell]
          rw [eq]
          exact g.frameRead (d := 0) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 2286)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure MarkAt (a : Invocation os) (s : Cpu) (off : Nat) (cur : Address) (payload xs : Wire)
    (q : Offers) (mark : Address) : Prop where
  loop : LoopAt a s off (endOf cur payload) xs q mark
  input : Span a.b (bytes s.mem) cur (payload ++ xs)
  start : s.regs.rax = cur
  last : s.regs.rcx = endOf cur payload

theorem duplicate (e : Loaded l a) (c : Children Cpu)
    (h : PayloadAt a s 2282 cur payload xs q mark 57) :
    ∃ t, Route engine os.profile a.b c ((duplicateLog os.profile a.b).map Observation.step) s t ∧
      MarkAt a t (if q.params.isSome then 2464 else 2292) cur payload xs q mark := by
  have g := h.loop.scan
  have f := g.exit
  have p0 : s.rip = a.b.entry + 2282 := f.pc
  have r0 := at_inst2282 e f.frame f.live p0
  let u := inst2282 s
  have p1 : u.rip = a.b.entry + 2286 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst2286 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (duplicateLog os.profile a.b) s (inst2286 u) := by
    simpa [observe,duplicateLog,Ea.addr,Ea.offset,Size.bytes,Regs.get,p0,p1,f.sp] using r0.append r1
  have flag : Cc.ne.eval u.flags = q.params.isSome := by
    change Cc.ne.eval (Flags.logic .b (s.mem.readSize .b s.regs.rsp &&& 16) s.undefBit.1 s.flags) = _
    rw [g.byteFlags e]
    rw [mask_params]
    cases q.params.isSome <;> rfl
  have run := Route.block (c := c) path (duplicateScope e)
  rw [inst2286,flag] at run
  cases eq : q.params.isSome
  · simp only [eq,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : u.rip + 6 = a.b.entry + 2292 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.loop.input,h.loop.cursor⟩,
      h.input,h.start,h.last⟩
  · simp only [eq,Bool.false_eq_true,if_true,if_false] at run ⊢
    have target : u.rip + 6 + 172 = a.b.entry + 2464 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2464) = true :=
      (e.executable _ (e.geometry.site (d := 2464) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.loop.input,h.loop.cursor⟩,
      h.input,h.start,h.last⟩

end Quic.OnClientHello.X86_64
