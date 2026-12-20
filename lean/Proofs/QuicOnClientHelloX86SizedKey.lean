import Proofs.QuicOnClientHelloX86Retry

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

structure SizedKey (a : Invocation os) (s : Cpu) (mark : Address) (payload : Wire) (key : Share) : Prop where
  exit : ExitAt a s 2382
  outside : Unpublished os.profile a.b (bytes a.initial.mem) (bytes s.mem)
  data : ∃ tail, Span a.b (bytes s.mem) mark (payload ++ tail)
  conn : s.regs.rbx = a.b.connection
  tls : s.regs.rbp = a.b.tls
  base : s.regs.r15 = a.b.stateBase
  ptr : wordAt (bytes s.mem) (cell os.profile a.b 8) = a.b.start + BitVec.ofNat 64 key.offset
  group : s.regs.r12 = BitVec.ofNat 64 key.group
  length : s.regs.r13 = BitVec.ofNat 64 key.count
  params : wordAt (bytes s.mem) (cell os.profile a.b 80) = mark ∧
    wordAt (bytes s.mem) (cell os.profile a.b 88) = endOf mark payload

variable {key : Share}

def keyChoiceLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+2359,5,[(.read,cell p b 24,8)]⟩,
   ⟨b.entry+2364,6,[]⟩,
   ⟨b.entry+2370,4,[]⟩,
   ⟨b.entry+2374,2,[]⟩]

theorem keyChoiceScope (e : Loaded l a) : Scoped os.profile a.b (keyChoiceLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2359)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.read,cell os.profile a.b 24,8))
      (show reads os.profile a.b (cell os.profile a.b 24) 8 from
        .inr (.inr (.inl (g.frameRead (d := 24) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 2364)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2370)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2374)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def keyShortLog (b : Buffers) : List Event :=
  [⟨b.entry+2376,6,[]⟩]

theorem keyShortScope (e : Loaded l a) : Scoped os.profile a.b (keyShortLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2376)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def keyLengthLog (p : Profile) (b : Buffers) (key : Share) :=
  keyChoiceLog p b ++ if key.group = 29 then keyShortLog b else []

theorem keyLengthRun (e : Loaded l a) (c : Children Cpu)
    (h : FlagsAt a s 2359 q mark) (someKey : q.share = some key) (params : q.params = some payload)
    (shape : (key.group = 29 ∧ key.count = 32) ∨ (key.group = 23 ∧ key.count = 65)) :
    ∃ t, Route engine os.profile a.b c ((keyLengthLog os.profile a.b key).map Observation.step) s t ∧
      SizedKey a t mark payload key := by
  have g := h.scan
  have f := g.exit
  have addr : s.regs.rsp+24 = cell os.profile a.b 24 := by rw [f.sp];rfl
  have grp : s.mem.readSize .q (s.regs.rsp+24) = BitVec.ofNat 64 key.group := by
    rw [addr,read_word _ _ (e.geometry.frameFit (d := 24) (by cases os <;> decide)),g.group,chosenGroup,someKey]
  have ptr : wordAt (bytes s.mem) (cell os.profile a.b 8) = a.b.start + BitVec.ofNat 64 key.offset := by
    rw [g.key,chosenKey,someKey]
  have p0 := f.pc
  have r0 := at_inst2359 (s := s) e f.frame f.live p0
  let u1 := inst2359 s
  have p1 : u1.rip = a.b.entry + 2364 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst2364 (s := u1) e f.frame f.live p1
  let u2 := inst2364 u1
  have p2 : u2.rip = a.b.entry + 2370 := by
    change u1.rip+6 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst2370 (s := u2) e f.frame f.live p2
  let u3 := inst2370 u2
  have p3 : u3.rip = a.b.entry + 2374 := by
    change u2.rip+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst2374 (s := u3) e f.frame f.live p3
  have path : Path engine os.profile a.b (keyChoiceLog os.profile a.b) s (inst2374 u3) := by
    unfold keyChoiceLog
    rw [← addr]
    simpa [observe,Ea.addr,Ea.offset,Size.bytes,Regs.get,p0,p1,p2,p3] using
      r0.append (r1.append (r2.append r3))
  have flag : Cc.ne.eval u3.flags = decide (BitVec.ofNat 64 key.group ≠ 29) := by
    change Cc.ne.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rsp+24)) 29 s.flags) = _
    rw [different,grp]
  have run := Route.block (c := c) path (keyChoiceScope e)
  rw [inst2374,flag] at run
  rw [keyLengthLog,List.map_append]
  rcases shape with ⟨v,len⟩|⟨v,len⟩
  · rw [v,if_neg (by decide)] at run
    rw [if_pos v]
    let u4 := {u3 with rip := u3.rip+2}
    have p4 : u4.rip = a.b.entry+2376 := by
      change u3.rip+2 = _
      rw [p3,BitVec.add_assoc];rfl
    have r4 := at_inst2376 (s := u4) e f.frame f.live p4
    have last : Path engine os.profile a.b (keyShortLog a.b) u4 (inst2376 u4) := by
      simpa [observe,keyShortLog,p4] using r4
    have p5 : (inst2376 u4).rip = a.b.entry + 2382 := by
      change u4.rip+6 = _
      rw [p4,BitVec.add_assoc];rfl
    exact ⟨_,run.append (.block last (keyShortScope e)),⟨f.frame,f.live,p5,f.sp,f.ambient,f.bank⟩,
      g.outside,g.deferred _ params,g.conn,g.tls,g.base,ptr,grp,by rw [len];rfl,g.params _ params⟩
  · rw [v,if_pos (by decide)] at run
    have canon : canonical (a.b.entry+2382) = true :=
      (e.executable _ (e.geometry.site (d := 2382) (by rw [size os];decide))).2
    have target : u3.rip+2+6 = a.b.entry+2382 := by rw [p3];simp only [BitVec.add_assoc];rfl
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    rw [if_neg (by omega),List.map_nil,List.append_nil]
    exact ⟨_,run,⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred _ params,
      g.conn,g.tls,g.base,ptr,grp,by rw [len];rfl,g.params _ params⟩

end Quic.OnClientHello.X86_64
