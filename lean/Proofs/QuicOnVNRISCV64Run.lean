import Proofs.RISCV64ResidentWord
import Proofs.QuicOnVNRISCV64

noncomputable section
namespace Quic.OnVN.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

theorem getWord (g : G) (m : RAMMachine) : g.get m =
    cast g.width ((m.regs.get? g.reg).getD (cast g.width.symm (0 : Word))) := by
  unfold G.get
  cases m.regs.get? g.reg <;> simp

def restored (first current : RAMMachine) : RAMMachine :=
  {current with regs := first.regs, mem := first.mem}

@[simp] theorem restorePut (first current : RAMMachine) (r : Register) (x : RegisterType r) :
    restored first (put current r x) = restored first current := by rfl

@[simp] theorem restorePatch (first current : RAMMachine) (p v : Word) :
    restored first (patchWord current p v) = restored first current := by
  unfold patchWord
  generalize List.range 8 = xs
  induction xs generalizing current with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, ih]; rfl

@[simp] theorem memPatch (current other : RAMMachine) (h : current.mem = other.mem) (p v : Word) :
    (patchWord current p v).mem = (patchWord other p v).mem := by
  unfold patchWord
  generalize List.range 8 = xs
  induction xs generalizing current other with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    unfold patchRAM
    rw [h]

@[simp] theorem Cursor.memWrite {l : Load .linuxRV} {s : State} {i : Nat} (c : Cursor l s i)
    (n : Nat) (g : G) (v : Word) : (c.writeStage n g v).cpu.mem = c.cpu.mem := rfl

@[simp] theorem Cursor.memBranch {l : Load .linuxRV} {s : State} {i : Nat} (c : Cursor l s i)
    (n j : Nat) (b : Bool) : (c.branchStage n j b).cpu.mem = c.cpu.mem := by cases b <;> rfl

@[simp] theorem Cursor.restoreWrite {l : Load .linuxRV} {s : State} {i : Nat}
    (c : Cursor l s i) (n : Nat) (g : G) (v : Word) :
    restored s.cpu (c.writeStage n g v).cpu = restored s.cpu c.cpu := rfl

@[simp] theorem Cursor.restoreBranch {l : Load .linuxRV} {s : State} {i : Nat}
    (c : Cursor l s i) (n j : Nat) (b : Bool) :
    restored s.cpu (c.branchStage n j b).cpu = restored s.cpu c.cpu := by cases b <;> rfl

@[simp] theorem Cursor.restoreStore {l : Load .linuxRV} {s : State} {i : Nat}
    (c : Cursor l s i) (n : Nat) (p v : Word) (safe : _) :
    restored s.cpu (c.storeStage n p v safe).cpu = restored s.cpu c.cpu := by
  change restored s.cpu (put (patchWord (c.stage n) p v) .PC _) = _
  simp [Cursor.stage]

def event (base : Word) (i n : Nat) (read write : Option (Word × Nat) := none) : Observation :=
  ⟨⟨.fetch, atOffset base i, if (atOffset base i).toNat % 4 = 0 then 4 else n⟩, read, write⟩

theorem alignedField {l : Load .linuxRV} {s : State} (entry : Loaded l s) (i : Nat) (hi : i % 8 = 0) :
    (atOffset (key l s).conn i).toNat % 8 = 0 := by
  rw [atOffset, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), entry.geometry.connAlign, hi]

theorem regA1 {l : Load .linuxRV} {s : State} :
    G.a1.get s.cpu = (key l s).conn := by simpa [key, reg, G.reg, G.width] using getWord .a1 s.cpu

theorem wordAt {l : Load .linuxRV} {s : State} {i : Nat} (c : Cursor l s i)
    (ptr : Word) (h : c.cpu.mem = s.cpu.mem) : loadResult s c.cpu ptr false = read s ptr := by
  unfold loadResult read view
  rw [h]
  rfl

theorem Cursor.finish {l : Load .linuxRV} {s : State} (entry : Loaded l s) (c : Cursor l s 132) :
    ∃ t, Steps l.actualEntry (returnAddress l) c.state
       [event l.actualEntry 132 2, event l.actualEntry 134 2] t ∧
       t.cpu.mem = c.cpu.mem ∧ reg t.cpu .x10 = 0 ∧
       t.cpu.regs.get? .PC = some (returnAddress l) ∧
       ResidentFrame s.footprint s.cpu t.cpu ∧
       restored s.cpu t.cpu = restored s.cpu c.cpu ∧ {t with cpu := s.cpu} = s := by
  let next := c.writeStage 2 .a0 0
  have imm : Prefix c next [observe c.cpu (atOffset l.actualEntry 132) 132 2] :=
    @Cursor.imm _ _ _ c entry (by decide +kernel) 2 .add 0 none .a0 rfl
  obtain ⟨run, framed⟩ := returnStep entry next.frame next.pc
  let remote := put (put (put next.cpu .nextPC (atOffset l.actualEntry 136)) .nextPC
    (returnAddress l)) .PC (returnAddress l)
  refine ⟨{s with cpu := remote}, ?_, rfl, ?_, read_put _ _ _, framed, rfl, rfl⟩
  · exact imm.steps run
  · have zero : G.a0.get remote = 0 := by
      simp [remote, G.getPC, G.getNextPC, next]
    have eq : G.a0.get remote = reg remote .x10 := by
      simpa [reg, G.reg, G.width] using getWord .a0 remote
    exact eq.symm.trans zero


theorem regConn (m : RAMMachine) : reg m .x11 = G.a1.get m := by
  simpa [reg, G.reg, G.width] using (getWord .a1 m).symm

def commitFields (f : Word) : List (Nat × Word) :=
  [(72, (f ||| 4) &&& ~~~512), (8, 4), (80, 0), (88, 7),
   (2296, 0), (2304, -1), (2336, 0), (2344, -1)]

def commitTrace (k : Public) : List Observation :=
  [event k.entry 84 4, event k.entry 88 4,
   event k.entry 92 2 none (some (atOffset k.conn 72, 8)),
   event k.entry 94 2, event k.entry 96 4 none (some (atOffset k.conn 8, 8)),
   event k.entry 100 4 none (some (atOffset k.conn 80, 8)),
   event k.entry 104 2, event k.entry 106 4 none (some (atOffset k.conn 88, 8)),
   event k.entry 110 4, event k.entry 114 4 none (some (atOffset k.conn 2296, 8)),
   event k.entry 118 2, event k.entry 120 4 none (some (atOffset k.conn 2304, 8)),
   event k.entry 124 4 none (some (atOffset k.conn 2336, 8)),
   event k.entry 128 4 none (some (atOffset k.conn 2344, 8))]

theorem unsignedOffset (base : Word) (i : Nat) (a : BitVec 12)
    (h : sign_extend (m := 64) a = BitVec.ofNat 64 i) :
    base + sign_extend a = atOffset base i := by rw [h]; rfl

theorem eligibleOwned (l : Load .linuxRV) (s : State)
    (i : Nat) (h : i ∈ [72,8,80,88,2296,2304,2336,2344]) :
    i ∈ (fields (readConnection (read s) (key l s).conn)).map Prod.fst := by
  simpa [fields, flagsOffset, stateOffset, errorOffset, reasonOffset, ptoOffset, lossOffset,
    closeOffset, pingOffset] using h

private theorem patchPutMem (m : RAMMachine) (r : Register) (x : RegisterType r) (p v : Word) :
    (patchWord (put m r x) p v).mem = (patchWord m p v).mem := memPatch _ _ rfl _ _

@[simp] theorem Cursor.memStore {l : Load .linuxRV} {s : State} {i : Nat} (c : Cursor l s i)
    (n : Nat) (p v : Word) (safe : _) :
    (c.storeStage n p v safe).cpu.mem = (patchWord c.cpu p v).mem := by
  change (patchWord (c.stage n) p v).mem = _
  exact patchPutMem _ _ _ _ _

@[simp] theorem keyEntry (l : Load .linuxRV) (s : State) : (key l s).entry = l.actualEntry := rfl

def commitProperty {l : Load .linuxRV} {s : State} (c : Cursor l s 84) (flags : Word) : Prop :=
  ∃ d : Cursor l s 132,
    Prefix c d (commitTrace (key l s)) ∧
    d.cpu.mem = applyWrites s (commitFields flags) ∧
    restored s.cpu d.cpu = restored s.cpu c.cpu

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 15000 in
set_option maxHeartbeats 10000000 in
theorem Cursor.commit {l : Load .linuxRV} {s : State} (c : Cursor l s 84) (entry : Loaded l s)
    (base : G.a1.get c.cpu = (key l s).conn) (flags : G.a3.get c.cpu = value)
    (mem : c.cpu.mem = s.cpu.mem) : commitProperty c value := by
  let c84 : Cursor l s 84 := c
  have memory84 : c84.cpu.mem = s.cpu.mem := mem
  let v84 := Imm.or.value (srcValue c84.cpu (some .a3)) (sign_extend (m := 64) 4#12)
  let c88 : Cursor l s 88 := c84.writeStage 4 .a3 v84
  have h84 : Prefix c84 c88 [observe c84.cpu (atOffset l.actualEntry 84) 84 4] :=
    @Cursor.imm _ _ _ c84 entry (by decide +kernel) 4 .or 4 (some .a3) .a3 rfl
  have memory88 : c88.cpu.mem = s.cpu.mem := memory84
  let v88 := Imm.and.value (srcValue c88.cpu (some .a3)) (sign_extend (m := 64) (-513 : BitVec 12))
  let c92 : Cursor l s 92 := c88.writeStage 4 .a3 v88
  have h88 : Prefix c88 c92 [observe c88.cpu (atOffset l.actualEntry 88) 88 4] :=
    @Cursor.imm _ _ _ c88 entry (by decide +kernel) 4 .and (-513) (some .a3) .a3 rfl
  have memory92 : c92.cpu.mem = s.cpu.mem := memory88
  have owned92 := eligibleOwned l s 72 (by decide +kernel)
  let p92 := atOffset (key l s).conn 72
  have at92 : loadAddress c92.cpu .a1 72 = p92 := by
    unfold loadAddress p92
    rw [show sign_extend (m := 64) (72 : BitVec 12) = (72 : Word) from rfl]
    simp [c84, c88, c92, srcValue, Imm.value, base, atOffset, BitVec.add_assoc]
  have value92 : srcValue c92.cpu (some .a3) = ((value ||| 4) &&& ~~~512 : Word) := by
    simp [c84, c88, c92, v84, v88, flags, srcValue, Imm.value] <;> rfl
  let c94 : Cursor l s 94 := c92.storeStage 2 (s.physical p92) (srcValue c92.cpu (some .a3))
    (fun k hk => (entry.storeLayout 72 owned92 k hk).2)
  have h92 : Prefix c92 c94 [observe c92.cpu (atOffset l.actualEntry 92) 92 2] :=
    @Cursor.store _ _ _ c92 entry (by decide +kernel) 2 72 .a1 (some .a3) 72 owned92 at92
      (show (loadAddress c92.cpu .a1 72).toNat % 8 = 0 by rw [at92]; exact alignedField entry 72 (by decide +kernel)) rfl
  let ram94 := patchWord s.cpu (s.physical p92) ((value ||| 4) &&& ~~~512 : Word)
  have memory94 : c94.cpu.mem = ram94.mem := by
    rw [show c94.cpu.mem = (patchWord c92.cpu (s.physical p92) (srcValue c92.cpu (some .a3))).mem from
      Cursor.memStore c92 2 _ _ _, value92]
    exact memPatch _ _ memory92 _ _
  let v94 := Imm.add.value (srcValue c94.cpu none) (sign_extend (m := 64) 4#12)
  let c96 : Cursor l s 96 := c94.writeStage 2 .t0 v94
  have h94 : Prefix c94 c96 [observe c94.cpu (atOffset l.actualEntry 94) 94 2] :=
    @Cursor.imm _ _ _ c94 entry (by decide +kernel) 2 .add 4 none .t0 rfl
  have memory96 : c96.cpu.mem = ram94.mem := memory94
  have owned96 := eligibleOwned l s 8 (by decide +kernel)
  let p96 := atOffset (key l s).conn 8
  have at96 : loadAddress c96.cpu .a1 8 = p96 := by
    unfold loadAddress p96
    rw [show sign_extend (m := 64) (8 : BitVec 12) = (8 : Word) from rfl]
    simp [c84, c88, c92, c94, c96, srcValue, Imm.value, base, atOffset, BitVec.add_assoc]
  have value96 : srcValue c96.cpu (some .t0) = (4 : Word) := by
    simp [c84, c88, c92, c94, c96, v94, srcValue, Imm.value] <;> rfl
  let c100 : Cursor l s 100 := c96.storeStage 4 (s.physical p96) (srcValue c96.cpu (some .t0))
    (fun k hk => (entry.storeLayout 8 owned96 k hk).2)
  have h96 : Prefix c96 c100 [observe c96.cpu (atOffset l.actualEntry 96) 96 4] :=
    @Cursor.store _ _ _ c96 entry (by decide +kernel) 4 8 .a1 (some .t0) 8 owned96 at96
      (show (loadAddress c96.cpu .a1 8).toNat % 8 = 0 by rw [at96]; exact alignedField entry 8 (by decide +kernel)) rfl
  let ram100 := patchWord ram94 (s.physical p96) (4 : Word)
  have memory100 : c100.cpu.mem = ram100.mem := by
    rw [show c100.cpu.mem = (patchWord c96.cpu (s.physical p96) (srcValue c96.cpu (some .t0))).mem from
      Cursor.memStore c96 4 _ _ _, value96]
    exact memPatch _ _ memory96 _ _
  have owned100 := eligibleOwned l s 80 (by decide +kernel)
  let p100 := atOffset (key l s).conn 80
  have at100 : loadAddress c100.cpu .a1 80 = p100 := by
    unfold loadAddress p100
    rw [show sign_extend (m := 64) (80 : BitVec 12) = (80 : Word) from rfl]
    simp [c84, c88, c92, c94, c96, c100, srcValue, Imm.value, base, atOffset, BitVec.add_assoc]
  let c104 : Cursor l s 104 := c100.storeStage 4 (s.physical p100) (srcValue c100.cpu none)
    (fun k hk => (entry.storeLayout 80 owned100 k hk).2)
  have h100 : Prefix c100 c104 [observe c100.cpu (atOffset l.actualEntry 100) 100 4] :=
    @Cursor.store _ _ _ c100 entry (by decide +kernel) 4 80 .a1 none 80 owned100 at100
      (show (loadAddress c100.cpu .a1 80).toNat % 8 = 0 by rw [at100]; exact alignedField entry 80 (by decide +kernel)) rfl
  let ram104 := patchWord ram100 (s.physical p100) (0 : Word)
  have memory104 : c104.cpu.mem = ram104.mem := by
    rw [show c104.cpu.mem = (patchWord c100.cpu (s.physical p100) (srcValue c100.cpu none)).mem from
      Cursor.memStore c100 4 _ _ _]
    exact memPatch _ _ memory100 _ _
  let v104 := Imm.add.value (srcValue c104.cpu none) (sign_extend (m := 64) 7#12)
  let c106 : Cursor l s 106 := c104.writeStage 2 .t0 v104
  have h104 : Prefix c104 c106 [observe c104.cpu (atOffset l.actualEntry 104) 104 2] :=
    @Cursor.imm _ _ _ c104 entry (by decide +kernel) 2 .add 7 none .t0 rfl
  have memory106 : c106.cpu.mem = ram104.mem := memory104
  have owned106 := eligibleOwned l s 88 (by decide +kernel)
  let p106 := atOffset (key l s).conn 88
  have at106 : loadAddress c106.cpu .a1 88 = p106 := by
    unfold loadAddress p106
    rw [show sign_extend (m := 64) (88 : BitVec 12) = (88 : Word) from rfl]
    simp [c84, c88, c92, c94, c96, c100, c104, c106, srcValue, Imm.value, base, atOffset, BitVec.add_assoc]
  have value106 : srcValue c106.cpu (some .t0) = (7 : Word) := by
    simp [c84, c88, c92, c94, c96, c100, c104, c106, v104, srcValue, Imm.value] <;> rfl
  let c110 : Cursor l s 110 := c106.storeStage 4 (s.physical p106) (srcValue c106.cpu (some .t0))
    (fun k hk => (entry.storeLayout 88 owned106 k hk).2)
  have h106 : Prefix c106 c110 [observe c106.cpu (atOffset l.actualEntry 106) 106 4] :=
    @Cursor.store _ _ _ c106 entry (by decide +kernel) 4 88 .a1 (some .t0) 88 owned106 at106
      (show (loadAddress c106.cpu .a1 88).toNat % 8 = 0 by rw [at106]; exact alignedField entry 88 (by decide +kernel)) rfl
  let ram110 := patchWord ram104 (s.physical p106) (7 : Word)
  have memory110 : c110.cpu.mem = ram110.mem := by
    rw [show c110.cpu.mem = (patchWord c106.cpu (s.physical p106) (srcValue c106.cpu (some .t0))).mem from
      Cursor.memStore c106 4 _ _ _, value106]
    exact memPatch _ _ memory106 _ _
  let v110 := Imm.add.value (srcValue c110.cpu (some .a1)) (sign_extend (m := 64) 2040#12)
  let c114 : Cursor l s 114 := c110.writeStage 4 .a1 v110
  have h110 : Prefix c110 c114 [observe c110.cpu (atOffset l.actualEntry 110) 110 4] :=
    @Cursor.imm _ _ _ c110 entry (by decide +kernel) 4 .add 2040 (some .a1) .a1 rfl
  have memory114 : c114.cpu.mem = ram110.mem := memory110
  have owned114 := eligibleOwned l s 2296 (by decide +kernel)
  let p114 := atOffset (key l s).conn 2296
  have at114 : loadAddress c114.cpu .a1 256 = p114 := by
    unfold loadAddress p114
    rw [show sign_extend (m := 64) (256 : BitVec 12) = (256 : Word) from rfl]
    simp [c84, c88, c92, c94, c96, c100, c104, c106, c110, c114, v110, srcValue, Imm.value, base, atOffset, BitVec.add_assoc] <;> rfl
  let c118 : Cursor l s 118 := c114.storeStage 4 (s.physical p114) (srcValue c114.cpu none)
    (fun k hk => (entry.storeLayout 2296 owned114 k hk).2)
  have h114 : Prefix c114 c118 [observe c114.cpu (atOffset l.actualEntry 114) 114 4] :=
    @Cursor.store _ _ _ c114 entry (by decide +kernel) 4 256 .a1 none 2296 owned114 at114
      (show (loadAddress c114.cpu .a1 256).toNat % 8 = 0 by rw [at114]; exact alignedField entry 2296 (by decide +kernel)) rfl
  let ram118 := patchWord ram110 (s.physical p114) (0 : Word)
  have memory118 : c118.cpu.mem = ram118.mem := by
    rw [show c118.cpu.mem = (patchWord c114.cpu (s.physical p114) (srcValue c114.cpu none)).mem from
      Cursor.memStore c114 4 _ _ _]
    exact memPatch _ _ memory114 _ _
  let v118 := Imm.add.value (srcValue c118.cpu none) (sign_extend (m := 64) (-1 : BitVec 12))
  let c120 : Cursor l s 120 := c118.writeStage 2 .t0 v118
  have h118 : Prefix c118 c120 [observe c118.cpu (atOffset l.actualEntry 118) 118 2] :=
    @Cursor.imm _ _ _ c118 entry (by decide +kernel) 2 .add (-1) none .t0 rfl
  have memory120 : c120.cpu.mem = ram118.mem := memory118
  have owned120 := eligibleOwned l s 2304 (by decide +kernel)
  let p120 := atOffset (key l s).conn 2304
  have at120 : loadAddress c120.cpu .a1 264 = p120 := by
    unfold loadAddress p120
    rw [show sign_extend (m := 64) (264 : BitVec 12) = (264 : Word) from rfl]
    simp [c84, c88, c92, c94, c96, c100, c104, c106, c110, c114, c118, c120, v110, srcValue, Imm.value, base, atOffset, BitVec.add_assoc] <;> rfl
  have value120 : srcValue c120.cpu (some .t0) = (-1 : Word) := by
    simp [c84, c88, c92, c94, c96, c100, c104, c106, c110, c114, c118, c120, v118, srcValue, Imm.value] <;> rfl
  let c124 : Cursor l s 124 := c120.storeStage 4 (s.physical p120) (srcValue c120.cpu (some .t0))
    (fun k hk => (entry.storeLayout 2304 owned120 k hk).2)
  have h120 : Prefix c120 c124 [observe c120.cpu (atOffset l.actualEntry 120) 120 4] :=
    @Cursor.store _ _ _ c120 entry (by decide +kernel) 4 264 .a1 (some .t0) 2304 owned120 at120
      (show (loadAddress c120.cpu .a1 264).toNat % 8 = 0 by rw [at120]; exact alignedField entry 2304 (by decide +kernel)) rfl
  let ram124 := patchWord ram118 (s.physical p120) (-1 : Word)
  have memory124 : c124.cpu.mem = ram124.mem := by
    rw [show c124.cpu.mem = (patchWord c120.cpu (s.physical p120) (srcValue c120.cpu (some .t0))).mem from
      Cursor.memStore c120 4 _ _ _, value120]
    exact memPatch _ _ memory120 _ _
  have owned124 := eligibleOwned l s 2336 (by decide +kernel)
  let p124 := atOffset (key l s).conn 2336
  have at124 : loadAddress c124.cpu .a1 296 = p124 := by
    unfold loadAddress p124
    rw [show sign_extend (m := 64) (296 : BitVec 12) = (296 : Word) from rfl]
    simp [c84, c88, c92, c94, c96, c100, c104, c106, c110, c114, c118, c120, c124, v110, srcValue, Imm.value, base, atOffset, BitVec.add_assoc] <;> rfl
  let c128 : Cursor l s 128 := c124.storeStage 4 (s.physical p124) (srcValue c124.cpu none)
    (fun k hk => (entry.storeLayout 2336 owned124 k hk).2)
  have h124 : Prefix c124 c128 [observe c124.cpu (atOffset l.actualEntry 124) 124 4] :=
    @Cursor.store _ _ _ c124 entry (by decide +kernel) 4 296 .a1 none 2336 owned124 at124
      (show (loadAddress c124.cpu .a1 296).toNat % 8 = 0 by rw [at124]; exact alignedField entry 2336 (by decide +kernel)) rfl
  let ram128 := patchWord ram124 (s.physical p124) (0 : Word)
  have memory128 : c128.cpu.mem = ram128.mem := by
    rw [show c128.cpu.mem = (patchWord c124.cpu (s.physical p124) (srcValue c124.cpu none)).mem from
      Cursor.memStore c124 4 _ _ _]
    exact memPatch _ _ memory124 _ _
  have owned128 := eligibleOwned l s 2344 (by decide +kernel)
  let p128 := atOffset (key l s).conn 2344
  have at128 : loadAddress c128.cpu .a1 304 = p128 := by
    unfold loadAddress p128
    rw [show sign_extend (m := 64) (304 : BitVec 12) = (304 : Word) from rfl]
    simp [c84, c88, c92, c94, c96, c100, c104, c106, c110, c114, c118, c120, c124, c128, v110, srcValue, Imm.value, base, atOffset, BitVec.add_assoc] <;> rfl
  have value128 : srcValue c128.cpu (some .t0) = (-1 : Word) := by
    simp [c84, c88, c92, c94, c96, c100, c104, c106, c110, c114, c118, c120, c124, c128, v118, srcValue, Imm.value] <;> rfl
  let c132 : Cursor l s 132 := c128.storeStage 4 (s.physical p128) (srcValue c128.cpu (some .t0))
    (fun k hk => (entry.storeLayout 2344 owned128 k hk).2)
  have h128 : Prefix c128 c132 [observe c128.cpu (atOffset l.actualEntry 128) 128 4] :=
    @Cursor.store _ _ _ c128 entry (by decide +kernel) 4 304 .a1 (some .t0) 2344 owned128 at128
      (show (loadAddress c128.cpu .a1 304).toNat % 8 = 0 by rw [at128]; exact alignedField entry 2344 (by decide +kernel)) rfl
  let ram132 := patchWord ram128 (s.physical p128) (-1 : Word)
  have memory132 : c132.cpu.mem = ram132.mem := by
    rw [show c132.cpu.mem = (patchWord c128.cpu (s.physical p128) (srcValue c128.cpu (some .t0))).mem from
      Cursor.memStore c128 4 _ _ _, value128]
    exact memPatch _ _ memory128 _ _
  refine ⟨c132, ?_, ?_, ?_⟩
  · have run := @Prefix.trans _ _ _ _ _ _ _ _ _ _ h84 h88
    have run := @Prefix.trans _ _ _ _ _ _ _ _ _ _ run h92
    have run := @Prefix.trans _ _ _ _ _ _ _ _ _ _ run h94
    have run := @Prefix.trans _ _ _ _ _ _ _ _ _ _ run h96
    have run := @Prefix.trans _ _ _ _ _ _ _ _ _ _ run h100
    have run := @Prefix.trans _ _ _ _ _ _ _ _ _ _ run h104
    have run := @Prefix.trans _ _ _ _ _ _ _ _ _ _ run h106
    have run := @Prefix.trans _ _ _ _ _ _ _ _ _ _ run h110
    have run := @Prefix.trans _ _ _ _ _ _ _ _ _ _ run h114
    have run := @Prefix.trans _ _ _ _ _ _ _ _ _ _ run h118
    have run := @Prefix.trans _ _ _ _ _ _ _ _ _ _ run h120
    have run := @Prefix.trans _ _ _ _ _ _ _ _ _ _ run h124
    have run := @Prefix.trans _ _ _ _ _ _ _ _ _ _ run h128
    simpa [commitTrace, observe, event, regConn, flagsOffset, stateOffset, errorOffset, reasonOffset, c84, c88, c92, c94, c96, c100, c104, c106, c110, c114, c118, c120, c124, c128, c132, v84, v88, v94, v104, v110, v118,
      srcValue, Imm.value, atOffset, BitVec.add_assoc, base] using run
  · exact memory132
  · simp [c84, c88, c92, c94, c96, c100, c104, c106, c110, c114, c118, c120, c124, c128, c132]

end Quic.OnVN.RISCV64
