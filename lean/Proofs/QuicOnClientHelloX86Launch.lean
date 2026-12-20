import Proofs.QuicOnClientHelloX86CertifyReader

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
variable {r : ReaderPlan os.profile} {lo : Address} {xs : Wire}

def launchLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+2419,5,[(.read,cell p b 80,8)]⟩,
   ⟨b.entry+2424,5,[(.read,cell p b 88,8)]⟩,
   ⟨b.entry+2429,5,[(.write,b.fp p-8,8)]⟩]

theorem launchScope (e : Loaded l a) : Scoped os.profile a.b (launchLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.restoreRead (off := 2419) (d := 80)
    (by rw [size os];decide) (by decide) (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 2424) (d := 88)
    (by rw [size os];decide) (by decide) (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 2429)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,a.b.fp os.profile-8,8))
      (show writes os.profile a.b (a.b.fp os.profile-8) 8 from
        .inr (.inl (g.retSlot (by cases os <;> rfl)).1)))) ?_
  exact .empty

open Quic.StreamFree.Registered (written wordPreserved submem)

theorem launchPush {t : Cpu} (e : Loaded l a)
    (push : bytes t.mem = written (bytes s.mem) (a.b.fp os.profile-8) (a.b.entry+2434))
    (h : Saved os.profile a.b (bytes s.mem) (saved a.initial)) :
    Unpublished os.profile a.b (bytes s.mem) (bytes t.mem) ∧
    Saved os.profile a.b (bytes t.mem) (saved a.initial) := by
  have g := e.geometry
  obtain ⟨ok,low,_⟩ := g.retSlot (by cases os <;> rfl)
  constructor
  · intro v hv _
    have miss : ¬ (Region.mk (a.b.fp os.profile - 8) 8).Contains v := fun hit => hv (submem ok hit)
    unfold Region.Contains at miss
    simp only [push,written,Quic.HeapAlloc.Write.apply,miss,if_false]
  · constructor
    intro d v mem
    have fit : d < frame os.profile := by
      simp only [saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
      rcases mem with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
        cases os <;> decide
    rw [push,wordPreserved _ _ _ _ (by rw [g.pos fit];omega),h.value d v mem]

structure Carried (a : Invocation os) (s : Cpu) (choice : Selection) : Prop where
  tls : s.regs.rbp = a.b.tls
  key : wordAt (bytes s.mem) (cell os.profile a.b 8) = keyWord a.b choice
  group : s.regs.r12 = groupWord choice
  length : s.regs.r13 = lengthWord choice

theorem launch {choice : Selection} (e : Loaded l a) (z : ReaderImage a r)
    (h : Selected a s lo xs choice) :
    ∃ t, Route engine os.profile a.b (children a r)
      ((launchLog os.profile a.b).map Observation.step) s t ∧ Calling a r t lo xs ∧ Carried a t choice := by
  have f := h.exit
  have target := readerTarget e.located e.link e.incoming.1
  obtain ⟨arg,limit⟩ := h.params
  obtain ⟨tail,span⟩ := h.data
  have p0 : s.rip = a.b.entry + 2419 := f.pc
  let u := inst2419 s
  have r0 := at_inst2419 (s := s) e f.frame f.live p0
  have p1 : u.rip = a.b.entry+2424 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  let w := inst2424 u
  have r1 := at_inst2424 (s := u) e f.frame f.live p1
  have p2 : w.rip = a.b.entry+2429 := by
    change u.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  have delta : a.b.child .params = a.b.entry + (-8320) := by rw [target];cases os <;> rfl
  have dest : canonical (a.b.entry+(-8320)) = true := by
    rw [← delta]
    apply (z.executable _ ?_).2
    simp only [Region.Contains,readerCode]
    cases os <;> simp only [Quic.HeapAlloc.X86_64.OS.profile] <;>
      exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by decide +kernel)⟩
  let t := inst2429 w
  have r2 := at_inst2429 (s := w) e f.frame f.live p2 dest
  have sp : w.regs.rsp = a.b.fp os.profile := f.sp
  have path : Path engine os.profile a.b (launchLog os.profile a.b) s t := by
    rw [sp] at r2
    have m : u.regs.rsp = a.b.fp os.profile := f.sp
    simpa [launchLog,observe,p0,p1,p2,Ea.addr,Ea.offset,Regs.get,Cpu.getReg,m,f.sp,cell] using
      r0.append (r1.append r2)
  have ret : w.rip+5 = a.b.entry+2434 := by rw [p2,BitVec.add_assoc];rfl
  have pc : t.rip = a.b.child .params := by
    change w.rip+5+(-10754) = _
    rw [ret,delta,BitVec.add_assoc];rfl
  have ok := (e.geometry.retSlot (by cases os <;> rfl)).1
  have pushed : t.mem = s.mem.writeSize .q (a.b.fp os.profile-8) (a.b.entry+2434) := by
    rw [← sp,← ret];rfl
  obtain ⟨fr,push⟩ := store_at (t := t) (x := a.b.fp os.profile-8) (w := a.b.entry+2434)
    e (s := s) f.frame (.inr (.inl ok)) pushed
  obtain ⟨change,bank⟩ := launchPush (s := s) (t := t) e push f.bank
  have link : t.mem.readSize .q (a.b.fp os.profile-8) = a.b.entry+2434 := by
    rw [read_word _ _ (subvalid e.geometry.scratch ok)]
    change wordAt (bytes t.mem) (a.b.fp os.profile-8) = _
    rw [push,Quic.StreamFree.Registered.wordWritten]
  have a0 : t.regs.rdi = lo := by
    change s.mem.readSize .q (s.regs.rsp+80) = _
    rw [f.sp]
    change s.mem.readSize .q (cell os.profile a.b 80) = _
    rw [read_word _ _ (e.geometry.frameFit (d := 80) (by cases os <;> decide))]
    exact arg
  have a1 : t.regs.rsi = endOf lo xs := by
    change s.mem.readSize .q (s.regs.rsp+88) = _
    rw [f.sp]
    change s.mem.readSize .q (cell os.profile a.b 88) = _
    rw [read_word _ _ (e.geometry.frameFit (d := 88) (by cases os <;> decide))]
    exact limit
  have slice := span.preserved e.geometry change
  have keep := h.outside.trans change
  have stack : t.regs.rsp = a.b.fp os.profile-8 := congrArg (fun v => v-8) sp
  have key : wordAt (bytes t.mem) (cell os.profile a.b 8) = keyWord a.b choice := by
    have low := (e.geometry.retSlot (by cases os <;> rfl)).2.1
    rw [push,wordPreserved _ _ _ _ (by rw [e.geometry.pos (i := 8) (by cases os <;> decide)];omega),h.key]
  exact ⟨t,.block path (launchScope e),⟨fr,keep,bank,f.ambient,by unfold liveReader;rw [a0,a1],
    certifyReader e z fr keep slice pc stack link a0 a1 h.conn f.live ((congrArg Prod.fst f.ambient).trans e.direction),slice.readerWire r⟩,h.tls,key,h.group,h.length⟩

end Quic.OnClientHello.X86_64
