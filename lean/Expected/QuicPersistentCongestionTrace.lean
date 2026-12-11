import Expected.QuicPersistentCongestionLinked

namespace Quic.PersistentCongestion

open Quic.CCLost (relativeAddress TraceEvent)

def unsignedOverflow (a b : Word) : Prop := 2^64 ≤ a.toNat + b.toNat
instance (a b : Word) : Decidable (unsignedOverflow a b) :=
  inferInstanceAs (Decidable (2^64 ≤ a.toNat + b.toNat))

/-- Only decisions on values admitted as public by the recovery caller can
affect this leaf's architectural trace. The latest RTT and writable words
are excluded from control and address generation. -/
structure PublicControls where
  fitVariance : Bool
  aboveVarianceFloor : Bool
  firstAddFits : Bool
  secondAddFits : Bool
  doubleFits : Bool
  tripleFits : Bool
  aboveDuration : Bool

def controls (state : RecoveryState) (span : Word) : PublicControls :=
  let scaled := state.variance <<< 2
  let aboveFloor := 1000 ≤ scaled.toNat
  let jitter := if aboveFloor then scaled else (1000 : Word)
  let subtotal := jitter + state.smoothedRTT
  let pto := subtotal + state.maxAckDelay
  let twice := pto + pto
  ⟨decide (state.variance >>> 62 = 0), decide aboveFloor,
   !decide (unsignedOverflow jitter state.smoothedRTT),
   !decide (unsignedOverflow subtotal state.maxAckDelay),
   !decide (unsignedOverflow pto pto), !decide (unsignedOverflow twice pto),
   decide ((twice+pto).toNat < span.toNat)⟩

inductive ISA where | x86 | arm | rv
  deriving DecidableEq

/-- Sequences through individual branch sites split the canonical path.
The separate variance floor is a conditional instruction on x86 and RV. -/
def sites (isa : ISA) (c : PublicControls) : List Nat :=
  let (start, scaled, floor, summed, delayed, doubled, tripled, compared, writes, exit) :=
    match isa with
    | .x86 => ([0,7,10,14], [16,20,26], [28], [33,40], [42,49], [51,54,57],
        [59,62], [64,67], [69,76,87,98], [105,107])
    | .arm => ([0,4,8], [12,16,20,24], [], [28,32,36], [40,44,48], [52,56],
        [60,64], [68,72,76], [80,84,88,92,96], [100,104])
    | .rv => ([0,2,6,8,12,16], [20,22,26], [30], [32,34,38,40,44,48],
        [52,54,58,60,64,68], [72,76], [80,84], [88,92], [96,98,102,104,108,110,114,118,122],
        [126,128])
  start ++ (if c.fitVariance then
    scaled ++ (if c.aboveVarianceFloor then [] else floor) ++ summed ++
    (if c.firstAddFits then delayed ++ (if c.secondAddFits then doubled ++
    (if c.doubleFits then tripled ++ (if c.tripleFits then compared ++
    (if c.aboveDuration then writes else []) else []) else []) else []) else [])
    else []) ++ exit

def readOffset (isa : ISA) (site : Nat) : Option Nat :=
  match isa, site with
  | .x86, 0 | .arm, 0 | .rv, 8 => some 0x8e8
  | .x86, 33 | .arm, 28 | .rv, 40 => some 0x8e0
  | .x86, 42 | .arm, 40 | .rv, 60 => some 0x830
  | .x86, 69 | .arm, 80 | .rv, 104 => some 0x8d0
  | _, _ => none

def writeOffset (isa : ISA) (site : Nat) : Option Nat :=
  match isa, site with
  | .x86, 76 | .arm, 88 | .rv, 114 => some 0x8b8
  | .x86, 87 | .arm, 92 | .rv, 118 => some 0x8c8
  | .x86, 98 | .arm, 96 | .rv, 122 => some 0x8d8
  | _, _ => none

structure Addresses where
  base : Word
  conn : Word
  span : Word
  stack : Word

def eventAt (isa : ISA) (a : Addresses) (site : Nat) : TraceEvent :=
  (relativeAddress a.base site,
    match isa, site with
    | .x86, 64 | .arm, 68 | .rv, 88 => some (a.span, 8)
    | .x86, 107 => some (a.stack, 8)
    | _, _ => (readOffset isa site).map fun off => (relativeAddress a.conn off, 8),
    (writeOffset isa site).map fun off => (relativeAddress a.conn off, 8))

def trace (isa : ISA) (a : Addresses) (control : PublicControls) : List TraceEvent :=
  (sites isa control).map (eventAt isa a)

def duration (retireCost : Nat) (eventCost : TraceEvent → Nat) (observed : List TraceEvent) : Nat :=
  observed.length * retireCost + (observed.map eventCost).sum

def ARM64.addresses (base : Word) (s : Arm64.State) : Addresses := ⟨base, conn s, spanPtr s, 0⟩
def X86_64.addresses (base : Word) (s : X86.Cpu) : Addresses := ⟨base, conn s, spanPtr s, s.regs.rsp⟩
def RISCV64.addresses (e : RISCV64.Entry) : Addresses := ⟨e.base, e.conn, e.span, 0⟩

def ARM64.observations (base : Word) (s : Arm64.State) : List TraceEvent :=
  trace .arm (addresses base s) (controls (before s) (s.mem.read64 (spanPtr s)))

def X86_64.observations (base : Word) (s : X86.Cpu) : List TraceEvent :=
  trace .x86 (addresses base s) (controls (before s) (s.mem.readSize .q (spanPtr s)))

def RISCV64.observations (e : RISCV64.Entry) : List TraceEvent :=
  trace .rv (addresses e) (controls (before e) (spanValue e))

def ARM64.ObservedExecution : Prop :=
  ∀ base s, Entry base s →
    ∃ t, Fetched (program base) s (observations base s) t ∧
      t.mem = referenceMemory s ∧ NormalReturn s t ∧ (observations base s).length ≤ 27

def X86_64.ObservedExecution : Prop :=
  ∀ base s, Entry base s →
    ∃ t, Fetched base s (observations base s) t ∧
      t.mem = referenceMemory s ∧ NormalReturn s t ∧ (observations base s).length ≤ 25

def RISCV64.ObservedExecution : Prop :=
  ∀ e : RISCV64.Entry,
    ∃ t, Fetched e.base e.initial (observations e) t ∧ t.mem = referenceMemory e ∧
      NormalReturn e t ∧ (observations e).length ≤ 39

end Quic.PersistentCongestion
