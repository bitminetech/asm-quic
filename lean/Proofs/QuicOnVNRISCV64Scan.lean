import Proofs.QuicOnVNRISCV64

noncomputable section
namespace Quic.OnVN.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

private theorem sumOffset (base : Word) (i j : Nat) :
    atOffset (atOffset base i) j = atOffset base (i+j) := by
  simp [atOffset, BitVec.ofNat_add, BitVec.add_assoc]

private theorem offsetNat {r : Region} (v : r.Valid) {i : Nat} (hi : i < r.size) :
    (atOffset r.base i).toNat = r.base.toNat + i := by
  have le : r.base.toNat + r.size ≤ 2^64 := v
  simp [atOffset, BitVec.toNat_add, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show r.base.toNat + i < 2^64 by omega)]

theorem wireLength (read : Word → UInt8) (p : Word) (n : Nat) :
    (wireBytes read p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih (p+1))

theorem wireSplit (read : Word → UInt8) (p : Word) (n : Nat) :
    wireBytes read p (n+4) =
      read p :: read (p+1) :: read (p+2) :: read (p+3) :: wireBytes read (p+4) n := by
  simp [wireBytes, BitVec.add_assoc]

def wireByte (s : State) (ptr : Word) : UInt8 := UInt8.ofBitVec ((view s s.cpu).byteAt ptr)

theorem byteAt {l : Load .linuxRV} {s : State} {i : Nat} (c : Cursor l s i)
    (ptr : Word) (h : c.cpu.mem = s.cpu.mem) :
    loadResult s c.cpu ptr true = (wireByte s ptr).toBitVec.zeroExtend 64 := by
  unfold loadResult wireByte view
  rw [h]
  simp [mappedBytes]

theorem scanFits {l : Load .linuxRV} {s : State} (entry : Loaded l s)
    (i : Nat) (h : i < (key l s).bytes.length) :
    (versionsRegion (key l s)).Contains (atOffset (key l s).versions i) := by
  have valid : (versionsRegion (key l s)).Valid := entry.geometry.valid _
    (by simp [sharedLoans])
  change (key l s).versions.toNat ≤ (atOffset (key l s).versions i).toNat ∧
    (atOffset (key l s).versions i).toNat < (key l s).versions.toNat + (key l s).bytes.length
  have eq : (atOffset (key l s).versions i).toNat = (key l s).versions.toNat + i :=
    offsetNat (r := versionsRegion (key l s)) valid h
  rw [eq]
  change _ ≤ _ + i ∧ _ + i < _ + _
  omega

private theorem zeroExtInject (a b : UInt8) :
    a.toBitVec.zeroExtend 64 = b.toBitVec.zeroExtend 64 ↔ a = b := by
  rw [← BitVec.toNat_inj]
  simp [BitVec.zeroExtend, UInt8.toNat_toBitVec, UInt8.toNat_inj]

private theorem orZero (a b : Word) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro eq
    have bits (i : Nat) : a.getLsbD i = false ∧ b.getLsbD i = false := by
      have h := congrArg (fun w : Word => w.getLsbD i) eq
      change (a ||| b).getLsbD i = (0#64).getLsbD i at h
      simpa using h
    exact ⟨BitVec.eq_of_getLsbD_eq fun i _ => by simpa using (bits i).1,
      BitVec.eq_of_getLsbD_eq fun i _ => by simpa using (bits i).2⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def wide (b : UInt8) : Word := b.toBitVec.zeroExtend 64

theorem versionTest (a b c d : UInt8) :
    (wide a ||| wide b ||| wide c ||| (wide d + (-1 : Word))) = 0 ↔ versionOne a b c d = true := by
  simp only [orZero, versionOne, Bool.and_eq_true, beq_iff_eq]
  have delta : wide d + (-1 : Word) = 0 ↔ d = 1 := by
    have move (w : Word) : w + (-1 : Word) = 0 ↔ w = 1 := by
      constructor
      · intro h
        have eq := congrArg (fun v : Word => v + 1) h
        simpa [BitVec.add_assoc] using eq
      · rintro rfl
        rfl
    rw [move]
    exact zeroExtInject d 1
  rw [delta]
  simp only [wide, show (0 : Word) = wide 0 from rfl, zeroExtInject]


def scanEvent (base : Word) (i n : Nat) (read : Option (Word × Nat) := none) : Observation :=
  ⟨⟨.fetch, atOffset base i, if (atOffset base i).toNat % 4 = 0 then 4 else n⟩, read, none⟩

def scanBodyTrace (base p : Word) : List Observation :=
  [scanEvent base 44 4 (some (p,1)), scanEvent base 48 4 (some (atOffset p 1,1)),
   scanEvent base 52 4 (some (atOffset p 2,1)), scanEvent base 56 4 (some (atOffset p 3,1)),
   scanEvent base 60 4, scanEvent base 64 4, scanEvent base 68 2, scanEvent base 70 4]

def branchTrace (base : Word) : List Observation := [scanEvent base 74 4]

def scanTailTrace (base : Word) : List Observation :=
  [scanEvent base 78 2, scanEvent base 80 2, scanEvent base 82 2]

theorem scanReg (g : G) (m : RAMMachine) :
    cast g.width (@reg m g.reg ⟨cast g.width.symm (0 : Word)⟩) = g.get m := by
  unfold G.get reg
  cases m.regs.get? g.reg <;> simp

def preserved (first current : RAMMachine) : Prop :=
  {current with regs := first.regs, mem := first.mem} = first

theorem preserveWrite {l : Load .linuxRV} {s : State} {i : Nat} {c : Cursor l s i}
    (h : preserved s.cpu c.cpu) (n : Nat) (g : G) (v : Word) :
    preserved s.cpu (c.writeStage n g v).cpu := h

theorem preserveBranch {l : Load .linuxRV} {s : State} {i : Nat} {c : Cursor l s i}
    (h : preserved s.cpu c.cpu) (n j : Nat) (taken : Bool) :
    preserved s.cpu (c.branchStage n j taken).cpu := by cases taken <;> exact h

structure ScanBody {l : Load .linuxRV} {s : State} (c : Cursor l s 44) (ptr : Word) where
  cursor : Cursor l s 74
  path : Prefix c cursor (scanBodyTrace l.actualEntry ptr)
  a0 : G.a0.get cursor.cpu = G.a0.get c.cpu
  a1 : G.a1.get cursor.cpu = G.a1.get c.cpu
  a2 : G.a2.get cursor.cpu = G.a2.get c.cpu
  a3 : G.a3.get cursor.cpu = G.a3.get c.cpu
  mem : cursor.cpu.mem = c.cpu.mem
  nonreg : preserved s.cpu c.cpu → preserved s.cpu cursor.cpu
  compare : (G.t0.get cursor.cpu = 0) ↔ versionOne (wireByte s ptr) (wireByte s (atOffset ptr 1))
    (wireByte s (atOffset ptr 2)) (wireByte s (atOffset ptr 3)) = true

set_option maxHeartbeats 3000000 in
theorem Cursor.scanBody {l : Load .linuxRV} {s : State} (c : Cursor l s 44) (entry : Loaded l s)
    (off : Nat) (pointer : G.a0.get c.cpu = atOffset (key l s).versions off)
    (bound : off + 4 ≤ (key l s).bytes.length) (unchanged : c.cpu.mem = s.cpu.mem) :
    Nonempty (ScanBody c (atOffset (key l s).versions off)) := by
  let ptr := atOffset (key l s).versions off
  let c44 : Cursor l s 44 := c
  have addr44 : loadAddress c44.cpu .a0 0 = atOffset ptr 0 := by
    unfold loadAddress
    rw [show sign_extend (m := 64) (0 : BitVec 12) = (0 : Word) from rfl]
    simp [c44, pointer, ptr, atOffset]
  let v44 := wide (wireByte s (atOffset ptr 0))
  let c48 : Cursor l s 48 := c44.writeStage 4 .t0 v44
  have h44 : Prefix c44 c48 [observe c44.cpu (atOffset l.actualEntry 44) 44 4] := by
    have hs : readScope (key l s) (loadAddress c44.cpu .a0 0) 1 := by
      rw [addr44]
      refine Or.inr ⟨rfl, ?_⟩
      unfold ptr
      rw [sumOffset]
      exact scanFits entry (off+0) (by omega)
    have hr := Cursor.load c44 entry (by decide +kernel) 4 0 .a0 .t0 true hs
      (Nat.mod_one _) rfl
    have same : c44.cpu.mem = s.cpu.mem := unchanged
    rw [addr44, byteAt c44 _ same] at hr
    exact hr
  have addr48 : loadAddress c48.cpu .a0 1 = atOffset ptr 1 := by
    unfold loadAddress
    rw [show sign_extend (m := 64) (1 : BitVec 12) = (1 : Word) from rfl]
    simp [c44, c48, pointer, ptr, atOffset]
  let v48 := wide (wireByte s (atOffset ptr 1))
  let c52 : Cursor l s 52 := c48.writeStage 4 .t1 v48
  have h48 : Prefix c48 c52 [observe c48.cpu (atOffset l.actualEntry 48) 48 4] := by
    have hs : readScope (key l s) (loadAddress c48.cpu .a0 1) 1 := by
      rw [addr48]
      refine Or.inr ⟨rfl, ?_⟩
      unfold ptr
      rw [sumOffset]
      exact scanFits entry (off+1) (by omega)
    have hr := Cursor.load c48 entry (by decide +kernel) 4 1 .a0 .t1 true hs
      (Nat.mod_one _) rfl
    have same : c48.cpu.mem = s.cpu.mem := unchanged
    rw [addr48, byteAt c48 _ same] at hr
    exact hr
  have addr52 : loadAddress c52.cpu .a0 2 = atOffset ptr 2 := by
    unfold loadAddress
    rw [show sign_extend (m := 64) (2 : BitVec 12) = (2 : Word) from rfl]
    simp [c44, c48, c52, pointer, ptr, atOffset]
  let v52 := wide (wireByte s (atOffset ptr 2))
  let c56 : Cursor l s 56 := c52.writeStage 4 .t2 v52
  have h52 : Prefix c52 c56 [observe c52.cpu (atOffset l.actualEntry 52) 52 4] := by
    have hs : readScope (key l s) (loadAddress c52.cpu .a0 2) 1 := by
      rw [addr52]
      refine Or.inr ⟨rfl, ?_⟩
      unfold ptr
      rw [sumOffset]
      exact scanFits entry (off+2) (by omega)
    have hr := Cursor.load c52 entry (by decide +kernel) 4 2 .a0 .t2 true hs
      (Nat.mod_one _) rfl
    have same : c52.cpu.mem = s.cpu.mem := unchanged
    rw [addr52, byteAt c52 _ same] at hr
    exact hr
  have addr56 : loadAddress c56.cpu .a0 3 = atOffset ptr 3 := by
    unfold loadAddress
    rw [show sign_extend (m := 64) (3 : BitVec 12) = (3 : Word) from rfl]
    simp [c44, c48, c52, c56, pointer, ptr, atOffset]
  let v56 := wide (wireByte s (atOffset ptr 3))
  let c60 : Cursor l s 60 := c56.writeStage 4 .a4 v56
  have h56 : Prefix c56 c60 [observe c56.cpu (atOffset l.actualEntry 56) 56 4] := by
    have hs : readScope (key l s) (loadAddress c56.cpu .a0 3) 1 := by
      rw [addr56]
      refine Or.inr ⟨rfl, ?_⟩
      unfold ptr
      rw [sumOffset]
      exact scanFits entry (off+3) (by omega)
    have hr := Cursor.load c56 entry (by decide +kernel) 4 3 .a0 .a4 true hs
      (Nat.mod_one _) rfl
    have same : c56.cpu.mem = s.cpu.mem := unchanged
    rw [addr56, byteAt c56 _ same] at hr
    exact hr
  let v60 := G.t0.get c60.cpu ||| G.t1.get c60.cpu
  let c64 : Cursor l s 64 := c60.writeStage 4 .t0 v60
  have h60 : Prefix c60 c64 [observe c60.cpu (atOffset l.actualEntry 60) 60 4] :=
    Cursor.orStep c60 entry (by decide +kernel) 4 .t0 .t1 .t0 rfl
  let v64 := G.t0.get c64.cpu ||| G.t2.get c64.cpu
  let c68 : Cursor l s 68 := c64.writeStage 4 .t0 v64
  have h64 : Prefix c64 c68 [observe c64.cpu (atOffset l.actualEntry 64) 64 4] :=
    Cursor.orStep c64 entry (by decide +kernel) 4 .t0 .t2 .t0 rfl
  let v68 := G.a4.get c68.cpu + (-1 : Word)
  let c70 : Cursor l s 70 := c68.writeStage 2 .a4 v68
  have h68 : Prefix c68 c70 [observe c68.cpu (atOffset l.actualEntry 68) 68 2] :=
    Cursor.imm c68 entry (by decide +kernel) 2 .add (-1) (some .a4) .a4 rfl
  let v70 := G.t0.get c70.cpu ||| G.a4.get c70.cpu
  let c74 : Cursor l s 74 := c70.writeStage 4 .t0 v70
  have h70 : Prefix c70 c74 [observe c70.cpu (atOffset l.actualEntry 70) 70 4] :=
    Cursor.orStep c70 entry (by decide +kernel) 4 .t0 .a4 .t0 rfl
  refine ⟨⟨c74, ?_, ?_, ?_, ?_, ?_, rfl, fun h => h, ?_⟩⟩
  · have run := h44.trans (h48.trans (h52.trans (h56.trans (h60.trans (h64.trans (h68.trans h70))))))
    have ver (m : RAMMachine) : reg m .x10 = G.a0.get m := by
      simpa [G.reg, G.width] using scanReg .a0 m
    simpa [scanBodyTrace, scanEvent, observe, c44, c48, c52, c56, c60, c64, c68, c70, c74, ver, pointer, ptr] using run
  · simp [c44, c48, c52, c56, c60, c64, c68, c70, c74]
  · simp [c44, c48, c52, c56, c60, c64, c68, c70, c74]
  · simp [c44, c48, c52, c56, c60, c64, c68, c70, c74]
  · simp [c44, c48, c52, c56, c60, c64, c68, c70, c74]
  · simpa [c44, c48, c52, c56, c60, c64, c68, c70, c74, v44, v48, v52, v56, v60, v64, v68, v70, atOffset] using versionTest
      (wireByte s ptr) (wireByte s (atOffset ptr 1)) (wireByte s (atOffset ptr 2))
      (wireByte s (atOffset ptr 3))


theorem branchOffset (base : Word) (i j : Nat) (a : BitVec 13)
    (h : BitVec.ofNat 64 i + sign_extend a = BitVec.ofNat 64 j) :
    atOffset base i + sign_extend a = atOffset base j := by
  simp only [atOffset, BitVec.add_assoc, h]

theorem Cursor.scanCompare {l : Load .linuxRV} {s : State} (c : Cursor l s 74)
    (entry : Loaded l s) (hit : Bool) (test : (G.t0.get c.cpu == 0) = hit) :
    Prefix c (c.branchStage 4 132 hit) (branchTrace l.actualEntry) := by
  exact Cursor.branch c entry (by decide +kernel) 4 132 (by decide +kernel)
    false hit 58 (some .t0) none (branchOffset _ 74 132 58 rfl) (by simpa [srcValue] using test) rfl

private theorem countMinus (n : Nat) :
    BitVec.ofNat 64 (n+4) + (-4 : Word) = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]
  change BitVec.ofNat 64 n + 0 = BitVec.ofNat 64 n
  exact BitVec.add_zero _

structure ScanTail {l : Load .linuxRV} {s : State} (c : Cursor l s 78) (more : Bool) (n : Nat) where
  cursor : Cursor l s (if more then 44 else 84)
  path : Prefix c cursor (scanTailTrace l.actualEntry)
  a0 : G.a0.get cursor.cpu = atOffset (G.a0.get c.cpu) 4
  a1 : G.a1.get cursor.cpu = G.a1.get c.cpu
  a2 : G.a2.get cursor.cpu = BitVec.ofNat 64 n
  a3 : G.a3.get cursor.cpu = G.a3.get c.cpu
  mem : cursor.cpu.mem = c.cpu.mem
  nonreg : preserved s.cpu c.cpu → preserved s.cpu cursor.cpu

theorem Cursor.scanTail {l : Load .linuxRV} {s : State} (c : Cursor l s 78) (entry : Loaded l s)
    (n : Nat) (count : G.a2.get c.cpu = BitVec.ofNat 64 (n+4)) (bound : n+4 < 2^64)
    (more : Bool) (moreSpec : decide (n ≠ 0) = more) : Nonempty (ScanTail c more n) := by
  let d : Cursor l s 80 := c.writeStage 2 .a0 (atOffset (G.a0.get c.cpu) 4)
  have h78 : Prefix c d [scanEvent l.actualEntry 78 2] :=
    Cursor.imm c entry (by decide +kernel) 2 .add 4 (some .a0) .a0 rfl
  let e : Cursor l s 82 := d.writeStage 2 .a2 (BitVec.ofNat 64 n)
  have h80 : Prefix d e [scanEvent l.actualEntry 80 2] := by
    have run := Cursor.imm d entry (by decide +kernel) 2 .add (-4) (some .a2) .a2 rfl
    have count' : G.a2.get d.cpu = BitVec.ofNat 64 (n+4) := by simpa [d] using count
    have value : Imm.add.value (srcValue d.cpu (some .a2)) (sign_extend (-4 : BitVec 12)) =
        BitVec.ofNat 64 n := by
      change G.a2.get d.cpu + (-4 : Word) = _
      rw [count']
      exact countMinus n
    rw [value] at run
    exact run
  let f : Cursor l s (if more then 44 else 84) := e.branchStage 2 44 more
  have nonzero : BitVec.ofNat 64 n ≠ 0 ↔ n ≠ 0 := by
    rw [ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
    rfl
  have h82 : Prefix e f [scanEvent l.actualEntry 82 2] := by
    apply Cursor.branch e entry (by decide +kernel) 2 44 (by decide +kernel) true more (-38) (some .a2)
      none (branchOffset _ 82 44 (-38) rfl) _ rfl
    have eCount : G.a2.get e.cpu = BitVec.ofNat 64 n := Cursor.getWriteSelf _ _ _ _
    rw [← moreSpec]
    simp only [srcValue, eCount]
    cases h : decide (n ≠ 0)
    · have hn : n = 0 := by simpa using h
      simp [hn]
    · have hn : BitVec.ofNat 64 n ≠ 0 := nonzero.mpr (by simpa using h)
      simpa using hn
  refine ⟨⟨f, h78.trans (h80.trans h82), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [f,e,d]
  · simp [f,e,d]
  · simp [f,e,d]
  · simp [f,e,d]
  · cases more <;> rfl
  · intro h
    exact preserveBranch (preserveWrite (preserveWrite h _ _ _) _ _ _) _ _ more


def scanSchedule (base ptr : Word) : List UInt8 → List Observation
  | a :: b :: c :: d :: rest =>
    scanBodyTrace base ptr ++ branchTrace base ++
      if versionOne a b c d then [] else scanTailTrace base ++ scanSchedule base (atOffset ptr 4) rest
  | _ => []

def scanWire (s : State) (p : Word) (n : Nat) : List UInt8 := wireBytes (wireByte s) p n

structure ScanDecision {l : Load .linuxRV} {s : State} (c : Cursor l s 44) (p : Word)
    (wire : List UInt8) (hit : Bool) where
  cursor : Cursor l s (if hit then 132 else 84)
  path : Prefix c cursor (scanSchedule l.actualEntry p wire)
  a1 : G.a1.get cursor.cpu = G.a1.get c.cpu
  a3 : G.a3.get cursor.cpu = G.a3.get c.cpu
  mem : cursor.cpu.mem = c.cpu.mem
  nonreg : preserved s.cpu c.cpu → preserved s.cpu cursor.cpu

set_option maxRecDepth 5000 in
set_option maxHeartbeats 12000000 in
theorem scan {l : Load .linuxRV} {s : State} (entry : Loaded l s) (c : Cursor l s 44)
    (off n : Nat) (bound : off+n ≤ (key l s).bytes.length)
    (positive : 0 < n) (modulo : n % 4 = 0)
    (pointer : G.a0.get c.cpu = atOffset (key l s).versions off)
    (count : G.a2.get c.cpu = BitVec.ofNat 64 n) (mem : c.cpu.mem = s.cpu.mem) :
    let p := atOffset (key l s).versions off
    let wire := scanWire s p n
    Nonempty (ScanDecision c p wire (containsOne wire)) := by
  induction n using Nat.strongRecOn generalizing off c with
  | ind n ih =>
    let p := atOffset (key l s).versions off
    have hsize : n < 2^64 := by
      have valid : (versionsRegion (key l s)).Valid := entry.geometry.valid _ (by simp [sharedLoans])
      have length : (key l s).bytes.length < 2^64 := by
        change (wireBytes _ _ _).length < 2^64
        rw [wireLength]
        exact BitVec.isLt _
      omega
    have four : 4 ≤ n := by omega
    let rem := n-4
    have nEq : n = rem+4 := by dsimp [rem]; omega
    let a := wireByte s p
    let b := wireByte s (atOffset p 1)
    let w := wireByte s (atOffset p 2)
    let d := wireByte s (atOffset p 3)
    let rest := scanWire s (atOffset p 4) rem
    have wire : scanWire s p n = a :: b :: w :: d :: rest := by
      change wireBytes _ _ n = _
      rw [nEq]
      exact wireSplit _ _ _
    change Nonempty (ScanDecision c p (scanWire s p n) (containsOne (scanWire s p n)))
    rw [wire]
    obtain ⟨block⟩ := c.scanBody entry off pointer (by omega) mem
    let body := block.cursor
    have compare : (G.t0.get body.cpu = 0) ↔ versionOne a b w d = true := block.compare
    by_cases v1 : versionOne a b w d = true
    · have hit : containsOne (a :: b :: w :: d :: rest) = true := by simp [containsOne, v1]
      rw [hit]
      let stop : Cursor l s 132 := body.branchStage 4 132 true
      have branch : Prefix body stop (branchTrace l.actualEntry) :=
        body.scanCompare entry true (beq_iff_eq.mpr (compare.mpr v1))
      have path := block.path.trans branch
      refine ⟨⟨stop, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simpa [scanSchedule, v1] using path
      · simpa [stop, body] using block.a1
      · simpa [stop, body] using block.a3
      · exact block.mem
      · exact fun h => preserveBranch (block.nonreg h) 4 132 true
    · have miss : versionOne a b w d = false := Bool.eq_false_iff.mpr v1
      let tail : Cursor l s 78 := body.branchStage 4 132 false
      have branch : Prefix body tail (branchTrace l.actualEntry) :=
        body.scanCompare entry false (beq_eq_false_iff_ne.mpr (fun he => v1 (compare.mp he)))
      have tailCount : G.a2.get tail.cpu = BitVec.ofNat 64 (rem+4) := by
        simp [tail, body, block.a2, ← nEq, count]
      have prefixPath := block.path.trans branch
      have tailMem : tail.cpu.mem = c.cpu.mem := block.mem
      have tailPreserved (h : preserved s.cpu c.cpu) : preserved s.cpu tail.cpu :=
        preserveBranch (block.nonreg h) 4 132 false
      by_cases exhausted : rem = 0
      · have hit : containsOne (a :: b :: w :: d :: rest) = false := by
          simp [containsOne, miss, rest, scanWire, exhausted, wireBytes]
        rw [hit]
        obtain ⟨done⟩ := tail.scanTail entry rem tailCount (by omega) false (by simp [exhausted])
        refine ⟨⟨done.cursor, ?_, ?_, ?_, done.mem.trans tailMem, fun h => done.nonreg (tailPreserved h)⟩⟩
        · simpa [scanSchedule, miss, rest, scanWire, exhausted, wireBytes, List.append_assoc] using
            prefixPath.trans done.path
        · simpa [tail, body, block.a1] using done.a1
        · simpa [tail, body, block.a3] using done.a3
      · obtain ⟨done⟩ := tail.scanTail entry rem tailCount (by omega) true (by simp [exhausted])
        have pos : 0 < rem := Nat.pos_of_ne_zero exhausted
        have dv : rem % 4 = 0 := by omega
        have arg : G.a0.get done.cursor.cpu = atOffset (key l s).versions (off+4) := by
          rw [done.a0, Cursor.getBranch, block.a0, pointer, sumOffset]
        have mem' := done.mem.trans (tailMem.trans mem)
        obtain ⟨loop⟩ := ih rem (by dsimp [rem]; omega) done.cursor (off+4) (by omega) pos dv arg done.a2 mem'
        have decision : containsOne (a :: b :: w :: d :: rest) = containsOne rest := by
          simp [containsOne, miss]
        rw [decision]
        have pointerEq : atOffset (key l s).versions (off+4) = atOffset p 4 :=
          (sumOffset _ _ _).symm
        have restEq : scanWire s (atOffset (key l s).versions (off+4)) rem = rest :=
          congrArg (fun t => scanWire s t rem) pointerEq
        obtain ⟨finish, loopPath, lastA1, lastA3, lastMem, lastPreserved⟩ := loop
        revert finish loopPath lastA1 lastA3 lastMem lastPreserved
        rw [restEq]
        intro finish loopPath lastA1 lastA3 lastMem lastPreserved
        have loopPath' : Prefix done.cursor finish (scanSchedule l.actualEntry (atOffset p 4) rest) := by
          rw [← pointerEq]
          exact loopPath
        refine ⟨⟨finish, ?_, ?_, ?_, lastMem.trans (done.mem.trans tailMem),
          fun h => lastPreserved (done.nonreg (tailPreserved h))⟩⟩
        · simpa [scanSchedule, miss, List.append_assoc] using prefixPath.trans (done.path.trans loopPath')
        · exact lastA1.trans (done.a1.trans ((Cursor.getBranch _ _ _ _ _).trans block.a1))
        · exact lastA3.trans (done.a3.trans ((Cursor.getBranch _ _ _ _ _).trans block.a3))

end Quic.OnVN.RISCV64
