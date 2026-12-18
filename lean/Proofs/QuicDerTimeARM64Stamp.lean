import Proofs.QuicDerTimeARM64Elapsed

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {n : Nat}

structure FullCount (a : Invocation os) (s : State) (n off : Nat) : Prop where
  live : Live a s off
  cycle : reg s 15 = (fromMarch (shiftedYear a.input n) (value a.input n 1) (value a.input n 2))
  clock : reg s 23 = clockWord a.input n

def fullCountLog (b : Buffers) : List Event :=
  [⟨b.entry + 464,4,[]⟩,
   ⟨b.entry + 468,4,[]⟩,
   ⟨b.entry + 472,4,[]⟩,
   ⟨b.entry + 476,4,[]⟩,
   ⟨b.entry + 480,4,[]⟩,
   ⟨b.entry + 484,4,[]⟩]

theorem fullCount (e : Loaded load a) (c : WithElapsed a s n 464) :
    ∃ t, Runs a (fullCountLog a.b) s t ∧ FullCount a t n 488 := by
  have h := c.live
  have p := h.atPC
  let u117 := opd287562d s
  have r116 := site116 e p
  have p117 : At a u117 468 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have r117 := site117 e p117
  let u118 := {u117 with regs := u117.regs.write 13 (146097#64), pc := u117.pc + 4}
  have imm117 : reg u117 13 = 15025#64 := rfl
  have e117 : opf2a0004d u117 = u118 := by
    have bits : ((15025#64 &&& ~~~(65535#64 <<< 16)) ||| (2#64 <<< 16)) = 146097#64 := by decide +kernel
    unfold opf2a0004d u118
    rw [imm117,bits]
  rw [e117] at r117
  have p118 : At a u118 472 := by
    refine ⟨?_,p117.live,p117.frame⟩
    change u117.pc + 4 = _
    rw [p117.pc,BitVec.add_assoc]
    rfl
  have r118 := site118 e p118
  let u119 := {u118 with regs := u118.regs.write 13 (146097#64), pc := u118.pc + 4}
  have imm118 : reg u118 13 = 146097#64 := rfl
  have e118 : opf2c0000d u118 = u119 := by
    have bits : ((146097#64 &&& ~~~(65535#64 <<< 32)) ||| (0#64 <<< 32)) = 146097#64 := by decide +kernel
    unfold opf2c0000d u119
    rw [imm118,bits]
  rw [e118] at r118
  have p119 : At a u119 476 := by
    refine ⟨?_,p118.live,p118.frame⟩
    change u118.pc + 4 = _
    rw [p118.pc,BitVec.add_assoc]
    rfl
  have r119 := site119 e p119
  let u120 := {u119 with regs := u119.regs.write 13 (146097#64), pc := u119.pc + 4}
  have imm119 : reg u119 13 = 146097#64 := rfl
  have e119 : opf2e0000d u119 = u120 := by
    have bits : ((146097#64 &&& ~~~(65535#64 <<< 48)) ||| (0#64 <<< 48)) = 146097#64 := by decide +kernel
    unfold opf2e0000d u120
    rw [imm119,bits]
  rw [e119] at r119
  have p120 : At a u120 480 := by
    refine ⟨?_,p119.live,p119.frame⟩
    change u119.pc + 4 = _
    rw [p119.pc,BitVec.add_assoc]
    rfl
  let u121 := op9b0d7d4f u120
  have r120 := site120 e p120
  have p121 : At a u121 484 := by
    refine ⟨?_,p120.live,p120.frame⟩
    change u120.pc + 4 = _
    rw [p120.pc,BitVec.add_assoc]
    rfl
  let u122 := op8b0e01ef u121
  have r121 := site121 e p121
  have p122 : At a u122 488 := by
    refine ⟨?_,p121.live,p121.frame⟩
    change u121.pc + 4 = _
    rw [p121.pc,BitVec.add_assoc]
    rfl
  have run := r116.append (r117.append (r118.append (r119.append (r120.append (r121)))))
  refine ⟨u122,run,⟨⟨p122.pc,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,?_,c.clock⟩
  · change reg s 10 * 146097 + reg s 14 = _
    rw [c.era,c.elapsed];rfl

theorem fullCountScope (e : Loaded load a) :
    Scoped os.profile a.b (fullCountLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 464) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 468) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 472) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 476) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 480) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 484) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure SinceEpoch (a : Invocation os) (s : State) (n off : Nat) : Prop where
  live : Live a s off
  diff : reg s 15 = ((fromMarch (shiftedYear a.input n) (value a.input n 1) (value a.input n 2)) - 719468)
  clock : reg s 23 = clockWord a.input n

def offsetEpochLog (b : Buffers) : List Event :=
  [⟨b.entry + 488,4,[]⟩,
   ⟨b.entry + 492,4,[]⟩,
   ⟨b.entry + 496,4,[]⟩,
   ⟨b.entry + 500,4,[]⟩,
   ⟨b.entry + 504,4,[]⟩]

theorem offsetEpoch (e : Loaded load a) (c : FullCount a s n 488) :
    ∃ t, Runs a (offsetEpochLog a.b) s t ∧ SinceEpoch a t n 508 := by
  have h := c.live
  have p := h.atPC
  let u123 := opd29f4d8d s
  have r122 := site122 e p
  have p123 : At a u123 492 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have r123 := site123 e p123
  let u124 := {u123 with regs := u123.regs.write 13 (719468#64), pc := u123.pc + 4}
  have imm123 : reg u123 13 = 64108#64 := rfl
  have e123 : opf2a0014d u123 = u124 := by
    have bits : ((64108#64 &&& ~~~(65535#64 <<< 16)) ||| (10#64 <<< 16)) = 719468#64 := by decide +kernel
    unfold opf2a0014d u124
    rw [imm123,bits]
  rw [e123] at r123
  have p124 : At a u124 496 := by
    refine ⟨?_,p123.live,p123.frame⟩
    change u123.pc + 4 = _
    rw [p123.pc,BitVec.add_assoc]
    rfl
  have r124 := site124 e p124
  let u125 := {u124 with regs := u124.regs.write 13 (719468#64), pc := u124.pc + 4}
  have imm124 : reg u124 13 = 719468#64 := rfl
  have e124 : opf2c0000d u124 = u125 := by
    have bits : ((719468#64 &&& ~~~(65535#64 <<< 32)) ||| (0#64 <<< 32)) = 719468#64 := by decide +kernel
    unfold opf2c0000d u125
    rw [imm124,bits]
  rw [e124] at r124
  have p125 : At a u125 500 := by
    refine ⟨?_,p124.live,p124.frame⟩
    change u124.pc + 4 = _
    rw [p124.pc,BitVec.add_assoc]
    rfl
  have r125 := site125 e p125
  let u126 := {u125 with regs := u125.regs.write 13 (719468#64), pc := u125.pc + 4}
  have imm125 : reg u125 13 = 719468#64 := rfl
  have e125 : opf2e0000d u125 = u126 := by
    have bits : ((719468#64 &&& ~~~(65535#64 <<< 48)) ||| (0#64 <<< 48)) = 719468#64 := by decide +kernel
    unfold opf2e0000d u126
    rw [imm125,bits]
  rw [e125] at r125
  have p126 : At a u126 504 := by
    refine ⟨?_,p125.live,p125.frame⟩
    change u125.pc + 4 = _
    rw [p125.pc,BitVec.add_assoc]
    rfl
  let u127 := opcb0d01ef u126
  have r126 := site126 e p126
  have p127 : At a u127 508 := by
    refine ⟨?_,p126.live,p126.frame⟩
    change u126.pc + 4 = _
    rw [p126.pc,BitVec.add_assoc]
    rfl
  have run := r122.append (r123.append (r124.append (r125.append (r126))))
  refine ⟨u127,run,⟨⟨p127.pc,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,?_,c.clock⟩
  · change reg s 15 - 719468 = _
    rw [c.cycle]

theorem offsetEpochScope (e : Loaded load a) :
    Scoped os.profile a.b (offsetEpochLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 488) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 492) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 496) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 500) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 504) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure Stamped (a : Invocation os) (s : State) (n off : Nat) : Prop where
  live : Live a s off
  result : reg s 0 = (unixWord a.input n)

def addTimeLog (b : Buffers) : List Event :=
  [⟨b.entry + 508,4,[]⟩,
   ⟨b.entry + 512,4,[]⟩,
   ⟨b.entry + 516,4,[]⟩,
   ⟨b.entry + 520,4,[]⟩,
   ⟨b.entry + 524,4,[]⟩]

theorem addTime (e : Loaded load a) (c : SinceEpoch a s n 508) :
    ∃ t, Runs a (addTimeLog a.b) s t ∧ Stamped a t n 528 := by
  have h := c.live
  have p := h.atPC
  let u128 := opd28a300d s
  have r127 := site127 e p
  have p128 : At a u128 512 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have r128 := site128 e p128
  let u129 := {u128 with regs := u128.regs.write 13 (86400#64), pc := u128.pc + 4}
  have imm128 : reg u128 13 = 20864#64 := rfl
  have e128 : opf2a0002d u128 = u129 := by
    have bits : ((20864#64 &&& ~~~(65535#64 <<< 16)) ||| (1#64 <<< 16)) = 86400#64 := by decide +kernel
    unfold opf2a0002d u129
    rw [imm128,bits]
  rw [e128] at r128
  have p129 : At a u129 516 := by
    refine ⟨?_,p128.live,p128.frame⟩
    change u128.pc + 4 = _
    rw [p128.pc,BitVec.add_assoc]
    rfl
  have r129 := site129 e p129
  let u130 := {u129 with regs := u129.regs.write 13 (86400#64), pc := u129.pc + 4}
  have imm129 : reg u129 13 = 86400#64 := rfl
  have e129 : opf2c0000d u129 = u130 := by
    have bits : ((86400#64 &&& ~~~(65535#64 <<< 32)) ||| (0#64 <<< 32)) = 86400#64 := by decide +kernel
    unfold opf2c0000d u130
    rw [imm129,bits]
  rw [e129] at r129
  have p130 : At a u130 520 := by
    refine ⟨?_,p129.live,p129.frame⟩
    change u129.pc + 4 = _
    rw [p129.pc,BitVec.add_assoc]
    rfl
  have r130 := site130 e p130
  let u131 := {u130 with regs := u130.regs.write 13 (86400#64), pc := u130.pc + 4}
  have imm130 : reg u130 13 = 86400#64 := rfl
  have e130 : opf2e0000d u130 = u131 := by
    have bits : ((86400#64 &&& ~~~(65535#64 <<< 48)) ||| (0#64 <<< 48)) = 86400#64 := by decide +kernel
    unfold opf2e0000d u131
    rw [imm130,bits]
  rw [e130] at r130
  have p131 : At a u131 524 := by
    refine ⟨?_,p130.live,p130.frame⟩
    change u130.pc + 4 = _
    rw [p130.pc,BitVec.add_assoc]
    rfl
  let u132 := op9b0d5de0 u131
  have r131 := site131 e p131
  have p132 : At a u132 528 := by
    refine ⟨?_,p131.live,p131.frame⟩
    change u131.pc + 4 = _
    rw [p131.pc,BitVec.add_assoc]
    rfl
  have run := r127.append (r128.append (r129.append (r130.append (r131))))
  refine ⟨u132,run,⟨⟨p132.pc,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,?_⟩
  · change reg s 23 + reg s 15 * 86400 = _
    rw [c.clock,c.diff,BitVec.add_comm];rfl

theorem addTimeScope (e : Loaded load a) :
    Scoped os.profile a.b (addTimeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 508) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 512) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 516) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 520) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 524) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.ARM64
