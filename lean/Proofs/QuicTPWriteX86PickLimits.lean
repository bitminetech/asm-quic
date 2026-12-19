import Proofs.QuicTPWriteX86Idle

namespace Quic.TPWrite.X86_64

open X86
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

variable {m₀ : Bytes}

def selectLog1 (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 108,3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 111,3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 114,5,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 119,5,[]⟩]

theorem Cursor.select1 (h : Cursor a m xs 108 s) (e : Loaded l a)
    (z : Environment a) (fit : xs.length + (TPInt.encode 3 1452).length ≤ 88) :
    ∃ t es, Route engine os.profile a.b (children a) ((selectLog1 a.b).map Observation.step ++ es) s t ∧
      IntegerTrace a 1 3 1452 xs.length es ∧
      Cursor a m (xs ++ TPInt.encode 3 1452) 190 t := by
  have g := e.geometry
  have scope : Scoped os.profile a.b (selectLog1 a.b) := by
    unfold selectLog1
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  have p0 := h.pc
  let u1 := op4889f8 s
  have r0 := site28 e p0
  have p1 : At a u1 111 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change s.rip + BitVec.ofNat 64 3 = _
    rw [p0.pc,BitVec.add_assoc];rfl
  let u2 := op4889c7 u1
  have r1 := site29 e p1
  have p2 : At a u2 114 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u1.rip + BitVec.ofNat 64 3 = _
    rw [p1.pc,BitVec.add_assoc];rfl
  let u3 := opbe03000000 u2
  have r2 := site30 e p2
  have p3 : At a u3 119 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u2.rip + BitVec.ofNat 64 5 = _
    rw [p2.pc,BitVec.add_assoc];rfl
  let u4 := opbaac050000 u3
  have r3 := site31 e p3
  have p4 : At a u4 124 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u3.rip + BitVec.ofNat 64 5 = _
    rw [p3.pc,BitVec.add_assoc];rfl
  have run := r0.append (r1.append (r2.append (r3)))
  have steps : Runs a (selectLog1 a.b) s u4 := by
    simp [observe,List.cons_append,List.nil_append,p0.pc,p1.pc,p2.pc,p3.pc] at run
    exact run
  have next : Cursor a m xs (putBegin 1) u4 := by
    refine ⟨p4,h.data,h.carry.next rfl ?_,h.dst,h.sp⟩
    intro j hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨t,es,route,trace,c⟩ := next.run (key := 3) (v := 1452) e z rfl rfl fit
  exact ⟨t,es,Route.append (.block steps scope) route,trace,c⟩

def selectLog2 (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 190,3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 193,3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 196,5,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 201,5,[(.read,b.config+104,8)]⟩]

theorem Cursor.select2 (h : Cursor a m xs 190 s) (e : Loaded l a)
    (input : Inputs a.b m₀ x) (initial : Stable os.profile a.b m m₀)
    (z : Environment a) (fit : xs.length + (TPInt.encode 4 x.maxData).length ≤ 88) :
    ∃ t es, Route engine os.profile a.b (children a) ((selectLog2 a.b).map Observation.step ++ es) s t ∧
      IntegerTrace a 2 4 x.maxData xs.length es ∧
      Cursor a m (xs ++ TPInt.encode 4 x.maxData) 272 t := by
  have g := e.geometry
  have w := input.maxDataWord g (initial.compose h.data.stable)
  have scope : Scoped os.profile a.b (selectLog2 a.b) := by
    unfold selectLog2
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess w.scope)) ?_
    exact Scoped.empty
  have p0 := h.pc
  let u1 := op4889f8 s
  have r0 := site48 e p0
  have p1 : At a u1 193 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change s.rip + BitVec.ofNat 64 3 = _
    rw [p0.pc,BitVec.add_assoc];rfl
  let u2 := op4889c7 u1
  have r1 := site49 e p1
  have p2 : At a u2 196 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u1.rip + BitVec.ofNat 64 3 = _
    rw [p1.pc,BitVec.add_assoc];rfl
  let u3 := opbe04000000 u2
  have r2 := site50 e p2
  have p3 : At a u3 201 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u2.rip + BitVec.ofNat 64 5 = _
    rw [p2.pc,BitVec.add_assoc];rfl
  let u4 := op498b542468 u3
  have r3 := site51 e p3
  have p4 : At a u4 206 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u3.rip + BitVec.ofNat 64 5 = _
    rw [p3.pc,BitVec.add_assoc];rfl
  have run := r0.append (r1.append (r2.append (r3)))
  have steps : Runs a (selectLog2 a.b) s u4 := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,List.cons_append,List.nil_append,p0.pc,p1.pc,p2.pc,p3.pc] at run
    unfold selectLog2
    rw [← h.carry.config]
    exact run
  have next : Cursor a m xs (putBegin 2) u4 := by
    refine ⟨p4,h.data,h.carry.next rfl ?_,h.dst,h.sp⟩
    intro j hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have value : u4.regs.rdx = BitVec.ofNat 64 x.maxData.val := by
    change s.mem.readSize .q (s.regs.r12+104) = _
    rw [h.carry.config,read_word _ _ w.fit,w.value]
  obtain ⟨t,es,route,trace,c⟩ := next.run (key := 4) (v := x.maxData) e z rfl value fit
  exact ⟨t,es,Route.append (.block steps scope) route,trace,c⟩

def selectLog3 (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 272,3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 275,3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 278,5,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 283,5,[(.read,b.config+112,8)]⟩]

theorem Cursor.select3 (h : Cursor a m xs 272 s) (e : Loaded l a)
    (input : Inputs a.b m₀ x) (initial : Stable os.profile a.b m m₀)
    (z : Environment a) (fit : xs.length + (TPInt.encode 5 x.streamData).length ≤ 88) :
    ∃ t es, Route engine os.profile a.b (children a) ((selectLog3 a.b).map Observation.step ++ es) s t ∧
      IntegerTrace a 3 5 x.streamData xs.length es ∧
      Cursor a m (xs ++ TPInt.encode 5 x.streamData) 354 t := by
  have g := e.geometry
  have w := input.streamDataWord g (initial.compose h.data.stable)
  have scope : Scoped os.profile a.b (selectLog3 a.b) := by
    unfold selectLog3
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess w.scope)) ?_
    exact Scoped.empty
  have p0 := h.pc
  let u1 := op4889f8 s
  have r0 := site68 e p0
  have p1 : At a u1 275 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change s.rip + BitVec.ofNat 64 3 = _
    rw [p0.pc,BitVec.add_assoc];rfl
  let u2 := op4889c7 u1
  have r1 := site69 e p1
  have p2 : At a u2 278 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u1.rip + BitVec.ofNat 64 3 = _
    rw [p1.pc,BitVec.add_assoc];rfl
  let u3 := opbe05000000 u2
  have r2 := site70 e p2
  have p3 : At a u3 283 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u2.rip + BitVec.ofNat 64 5 = _
    rw [p2.pc,BitVec.add_assoc];rfl
  let u4 := op498b542470 u3
  have r3 := site71 e p3
  have p4 : At a u4 288 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u3.rip + BitVec.ofNat 64 5 = _
    rw [p3.pc,BitVec.add_assoc];rfl
  have run := r0.append (r1.append (r2.append (r3)))
  have steps : Runs a (selectLog3 a.b) s u4 := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,List.cons_append,List.nil_append,p0.pc,p1.pc,p2.pc,p3.pc] at run
    unfold selectLog3
    rw [← h.carry.config]
    exact run
  have next : Cursor a m xs (putBegin 3) u4 := by
    refine ⟨p4,h.data,h.carry.next rfl ?_,h.dst,h.sp⟩
    intro j hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have value : u4.regs.rdx = BitVec.ofNat 64 x.streamData.val := by
    change s.mem.readSize .q (s.regs.r12+112) = _
    rw [h.carry.config,read_word _ _ w.fit,w.value]
  obtain ⟨t,es,route,trace,c⟩ := next.run (key := 5) (v := x.streamData) e z rfl value fit
  exact ⟨t,es,Route.append (.block steps scope) route,trace,c⟩

def selectLog4 (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 354,3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 357,3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 360,5,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 365,5,[(.read,b.config+112,8)]⟩]

theorem Cursor.select4 (h : Cursor a m xs 354 s) (e : Loaded l a)
    (input : Inputs a.b m₀ x) (initial : Stable os.profile a.b m m₀)
    (z : Environment a) (fit : xs.length + (TPInt.encode 6 x.streamData).length ≤ 88) :
    ∃ t es, Route engine os.profile a.b (children a) ((selectLog4 a.b).map Observation.step ++ es) s t ∧
      IntegerTrace a 4 6 x.streamData xs.length es ∧
      Cursor a m (xs ++ TPInt.encode 6 x.streamData) 436 t := by
  have g := e.geometry
  have w := input.streamDataWord g (initial.compose h.data.stable)
  have scope : Scoped os.profile a.b (selectLog4 a.b) := by
    unfold selectLog4
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess w.scope)) ?_
    exact Scoped.empty
  have p0 := h.pc
  let u1 := op4889f8 s
  have r0 := site88 e p0
  have p1 : At a u1 357 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change s.rip + BitVec.ofNat 64 3 = _
    rw [p0.pc,BitVec.add_assoc];rfl
  let u2 := op4889c7 u1
  have r1 := site89 e p1
  have p2 : At a u2 360 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u1.rip + BitVec.ofNat 64 3 = _
    rw [p1.pc,BitVec.add_assoc];rfl
  let u3 := opbe06000000 u2
  have r2 := site90 e p2
  have p3 : At a u3 365 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u2.rip + BitVec.ofNat 64 5 = _
    rw [p2.pc,BitVec.add_assoc];rfl
  let u4 := op498b542470 u3
  have r3 := site91 e p3
  have p4 : At a u4 370 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u3.rip + BitVec.ofNat 64 5 = _
    rw [p3.pc,BitVec.add_assoc];rfl
  have run := r0.append (r1.append (r2.append (r3)))
  have steps : Runs a (selectLog4 a.b) s u4 := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,List.cons_append,List.nil_append,p0.pc,p1.pc,p2.pc,p3.pc] at run
    unfold selectLog4
    rw [← h.carry.config]
    exact run
  have next : Cursor a m xs (putBegin 4) u4 := by
    refine ⟨p4,h.data,h.carry.next rfl ?_,h.dst,h.sp⟩
    intro j hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have value : u4.regs.rdx = BitVec.ofNat 64 x.streamData.val := by
    change s.mem.readSize .q (s.regs.r12+112) = _
    rw [h.carry.config,read_word _ _ w.fit,w.value]
  obtain ⟨t,es,route,trace,c⟩ := next.run (key := 6) (v := x.streamData) e z rfl value fit
  exact ⟨t,es,Route.append (.block steps scope) route,trace,c⟩

def selectLog5 (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 436,3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 439,3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 442,5,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 447,5,[(.read,b.config+120,8)]⟩]

theorem Cursor.select5 (h : Cursor a m xs 436 s) (e : Loaded l a)
    (input : Inputs a.b m₀ x) (initial : Stable os.profile a.b m m₀)
    (z : Environment a) (fit : xs.length + (TPInt.encode 8 x.maxStreams).length ≤ 88) :
    ∃ t es, Route engine os.profile a.b (children a) ((selectLog5 a.b).map Observation.step ++ es) s t ∧
      IntegerTrace a 5 8 x.maxStreams xs.length es ∧
      Cursor a m (xs ++ TPInt.encode 8 x.maxStreams) 518 t := by
  have g := e.geometry
  have w := input.maxStreamsWord g (initial.compose h.data.stable)
  have scope : Scoped os.profile a.b (selectLog5 a.b) := by
    unfold selectLog5
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess w.scope)) ?_
    exact Scoped.empty
  have p0 := h.pc
  let u1 := op4889f8 s
  have r0 := site108 e p0
  have p1 : At a u1 439 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change s.rip + BitVec.ofNat 64 3 = _
    rw [p0.pc,BitVec.add_assoc];rfl
  let u2 := op4889c7 u1
  have r1 := site109 e p1
  have p2 : At a u2 442 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u1.rip + BitVec.ofNat 64 3 = _
    rw [p1.pc,BitVec.add_assoc];rfl
  let u3 := opbe08000000 u2
  have r2 := site110 e p2
  have p3 : At a u3 447 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u2.rip + BitVec.ofNat 64 5 = _
    rw [p2.pc,BitVec.add_assoc];rfl
  let u4 := op498b542478 u3
  have r3 := site111 e p3
  have p4 : At a u4 452 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u3.rip + BitVec.ofNat 64 5 = _
    rw [p3.pc,BitVec.add_assoc];rfl
  have run := r0.append (r1.append (r2.append (r3)))
  have steps : Runs a (selectLog5 a.b) s u4 := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,List.cons_append,List.nil_append,p0.pc,p1.pc,p2.pc,p3.pc] at run
    unfold selectLog5
    rw [← h.carry.config]
    exact run
  have next : Cursor a m xs (putBegin 5) u4 := by
    refine ⟨p4,h.data,h.carry.next rfl ?_,h.dst,h.sp⟩
    intro j hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have value : u4.regs.rdx = BitVec.ofNat 64 x.maxStreams.val := by
    change s.mem.readSize .q (s.regs.r12+120) = _
    rw [h.carry.config,read_word _ _ w.fit,w.value]
  obtain ⟨t,es,route,trace,c⟩ := next.run (key := 8) (v := x.maxStreams) e z rfl value fit
  exact ⟨t,es,Route.append (.block steps scope) route,trace,c⟩

end Quic.TPWrite.X86_64
