import Proofs.RISCV64ResidentWord
import Proofs.QuicOnVNRISCV64Decode
import Proofs.QuicOnVNReference
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.OnVN.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

private theorem offsetFacts (i : Nat) (h : i ∈ offsets) : i < 136 ∧ i % 2 = 0 := by
  have all : offsets.all (fun i => decide (i < 136 ∧ i % 2 = 0)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all _ h)

private theorem sumOffset (base : Word) (i j : Nat) :
    atOffset (atOffset base i) j = atOffset base (i+j) := by
  simp [atOffset, BitVec.ofNat_add, BitVec.add_assoc]

private theorem offsetNat {r : Region} (v : r.Valid) {i : Nat} (hi : i < r.size) :
    (atOffset r.base i).toNat = r.base.toNat + i := by
  have le : r.base.toNat + r.size ≤ 2^64 := v
  simp [atOffset, BitVec.toNat_add, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show r.base.toNat + i < 2^64 by omega)]

private theorem codeSite {l : Load .linuxRV} {s : State} (entry : Loaded l s) (i : Nat) (hi : i ∈ offsets) :
    (atOffset l.actualEntry i).toNat = l.actualEntry.toNat + i := by
  let r := code .linuxRV (key l s)
  have valid : r.Valid := entry.geometry.valid _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact offsetNat valid (show i < 138 from by have := (offsetFacts i hi).1; omega)

private theorem siteAligned {l : Load .linuxRV} {s : State} (entry : Loaded l s) (i : Nat) (hi : i ∈ offsets) :
    Sail.BitVec.access (atOffset l.actualEntry i) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  rw [codeSite entry i hi]
  have := entry.align
  have := (offsetFacts i hi).2
  omega

private theorem siteAway {l : Load .linuxRV} {s : State} (entry : Loaded l s) (i : Nat) (hi : i ∈ offsets) :
    atOffset l.actualEntry i ≠ returnAddress l := by
  intro eq
  apply entry.geometry.resume
  change (code .linuxRV (key l s)).Contains (returnAddress l)
  rw [← eq]
  change l.actualEntry.toNat ≤ (atOffset l.actualEntry i).toNat ∧
    (atOffset l.actualEntry i).toNat < l.actualEntry.toNat + 138
  rw [codeSite entry i hi]
  have := (offsetFacts i hi).1
  omega

theorem siteRetires {l : Load .linuxRV} {s : State} (entry : Loaded l s)
    (framed : ResidentFrame s.footprint s.cpu live) (i : Nat) (hi : i ∈ offsets)
    (pc : live.regs.get? .PC = some (atOffset l.actualEntry i)) (n : Nat) (ins : instruction)
    (decoded : expandedAt i = some (n, ins))
    (effect : (execute ins).run (put live .nextPC (atOffset (atOffset l.actualEntry i) n)) =
      .ok (.Retire_Success ()) after)
    (next : after.regs.get? .nextPC = some target)
    (expanded : expand ins = ins) :
    ∃ raw, fetchDecode.run live = .ok (some (n, raw)) live ∧
      (retireFetched execute).run live = .ok true (put after .PC target) := by
  obtain ⟨raw, fetch, op⟩ := fetchedExpanded entry framed i hi pc (siteAligned entry i hi)
  rw [decoded] at fetch op
  change fetchDecode.run live = .ok (some (n, raw)) live at fetch
  change expand raw = ins at op
  have eq : execute raw = execute ins := by unfold execute; rw [op, expanded]
  refine ⟨raw, fetch, retire_of_fetchDecode _ _ _ _ _ _ pc fetch ?_ next⟩
  rw [eq]
  exact effect

theorem returnStep {l : Load .linuxRV} {s : State} (entry : Loaded l s)
    (framed : ResidentFrame s.footprint s.cpu live)
    (pc : live.regs.get? .PC = some (atOffset l.actualEntry 134)) :
    let ret := returnAddress l
    let stage := put live .nextPC (atOffset l.actualEntry 136)
    let out := put (put stage .nextPC ret) .PC ret
    Steps l.actualEntry ret {s with cpu := live}
      [observe live (atOffset l.actualEntry 134) 134 2] {s with cpu := out} ∧
      ResidentFrame s.footprint s.cpu out := by
  dsimp only
  let stage := put live .nextPC (atOffset l.actualEntry 136)
  let ret := returnAddress l
  have ch := resident_trans framed (resident_put s.footprint live .nextPC
    (atOffset l.actualEntry 136) (by simp [ScratchRegister]))
  have register : stage.regs.get? .x1 = some ret := by
    rw [← ch.1 .x1 (by simp [ScratchRegister])]
    exact entry.link
  have compressed := zca_of_frame ch.protectedFrame entry.misa
  have landing := landing_disabled_of_frame ch.protectedFrame entry.misa entry.senvcfg entry.menvcfg entry.user
  have aligned := halfword_aligned_of_toNat ret entry.returnAlign
  have exec := run_link_return stage ret (atOffset l.actualEntry 136) register
    (read_put _ _ _) aligned compressed landing
  let finish := put stage .nextPC ret
  have effect : (execute (.JALR (0, .Regidx 1, .Regidx 0))).run
      (put live .nextPC (atOffset (atOffset l.actualEntry 134) 2)) = .ok (.Retire_Success ()) finish := by
    rw [sumOffset]
    exact exec
  have here : 134 ∈ offsets := by decide +kernel
  obtain ⟨raw, fetched, retired⟩ :=
    siteRetires entry framed 134 here pc 2 _ rfl effect (read_put _ _ _) rfl
  refine ⟨.step here pc (siteAway entry 134 here) fetched retired
    (.returned _ (read_put _ _ _)), ?_⟩
  exact resident_trans ch (resident_trans (resident_put s.footprint stage .nextPC ret (by simp [ScratchRegister]))
    (resident_put s.footprint finish .PC ret (by simp [ScratchRegister])))

inductive G where
  | t0 | t1 | t2 | a0 | a1 | a2 | a3 | a4
  deriving DecidableEq

def G.reg : G → Register
  | .t0 => .x5 | .t1 => .x6 | .t2 => .x7
  | .a0 => .x10 | .a1 => .x11 | .a2 => .x12 | .a3 => .x13 | .a4 => .x14

def G.index : G → BitVec 5
  | .t0 => 5 | .t1 => 6 | .t2 => 7
  | .a0 => 10 | .a1 => 11 | .a2 => 12 | .a3 => 13 | .a4 => 14

theorem G.width (g : G) : RegisterType g.reg = Word := by cases g <;> rfl

def G.get (g : G) (s : RAMMachine) : Word :=
  ((s.regs.get? g.reg).map (cast g.width)).getD 0

def G.set (g : G) (s : RAMMachine) (v : Word) : RAMMachine := put s g.reg (cast g.width.symm v)

def Complete (s : RAMMachine) : Prop := ∀ g : G, (s.regs.get? g.reg).isSome

theorem G.read (g : G) (s : RAMMachine) (present : Complete s) :
    (rX_bits (.Regidx g.index)).run s = .ok (g.get s) s := by
  have h := present g
  have avail : s.regs.get? g.reg = some (cast g.width.symm (g.get s)) := by
    unfold G.get
    cases eq : s.regs.get? g.reg with
    | none => simp [eq] at h
    | some v => simp
  have read := run_read s g.reg _ avail
  cases g <;>
    simp [G.reg, G.index, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] at read ⊢ <;>
    rw [read] <;> rfl

theorem G.write (g : G) (s : RAMMachine) (v : Word) :
    (wX_bits (.Regidx g.index) v).run s = .ok () (g.set s v) := by cases g <;> rfl

theorem G.getSet (g : G) (s : RAMMachine) (x : Word) : g.get (g.set s x) = x := by
  simp [G.get, G.set, read_put]

theorem G.getOther (g q : G) (s : RAMMachine) (x : Word) (neq : g ≠ q) :
    g.get (q.set s x) = g.get s := by
  unfold G.get G.set
  rw [read_put_other _ _ _ _ (by cases g <;> cases q <;> simp_all [G.reg])]

theorem G.getPC (g : G) (s : RAMMachine) (pc : Word) : g.get (put s .PC pc) = g.get s := by
  unfold G.get
  rw [read_put_other _ _ _ _ (by cases g <;> decide)]

theorem G.getNextPC (g : G) (s : RAMMachine) (pc : Word) : g.get (put s .nextPC pc) = g.get s := by
  unfold G.get
  rw [read_put_other _ _ _ _ (by cases g <;> decide)]

theorem Complete.put (s : RAMMachine) (r : Register) (x : RegisterType r) (h : Complete s) :
    Complete (Quic.RISCV64.LinuxRAM.put s r x) := by
  intro g
  by_cases eq : g.reg = r
  · subst r
    rw [read_put]
    rfl
  · rw [read_put_other _ _ _ _ eq]
    exact h g

private theorem completeEntry {l : Load .linuxRV} {s : State} (h : Loaded l s) : Complete s.cpu := by
  intro g
  apply h.registers
  cases g <;> decide +kernel

private theorem G.setFrame (g : G) (s : RAMMachine) (x : Word) (fp : Nat → Prop) :
    ResidentFrame fp s (g.set s x) := by
  apply resident_put
  cases g <;> simp [G.reg, ScratchRegister]

def srcIndex : Option G → regidx
  | none => .Regidx 0
  | some g => .Regidx g.index

def srcValue (s : RAMMachine) : Option G → Word
  | none => 0
  | some g => g.get s

theorem readSource (r : Option G) (s : RAMMachine) (h : Complete s) :
    (rX_bits (srcIndex r)).run s = .ok (srcValue s r) s := by
  cases r with
  | none => rfl
  | some g => exact g.read s h

private theorem nextStageFrame (initial s : RAMMachine) (fp : Nat → Prop) (a : Word)
    (h : ResidentFrame fp initial s) : ResidentFrame fp initial (put s .nextPC a) :=
  resident_trans h (resident_put fp s .nextPC a (by simp [ScratchRegister]))


structure Cursor (l : Load .linuxRV) (s : State) (i : Nat) where
  cpu : RAMMachine
  pc : cpu.regs.get? .PC = some (atOffset l.actualEntry i)
  complete : Complete cpu
  frame : ResidentFrame s.footprint s.cpu cpu

def Cursor.state {l : Load .linuxRV} {s : State} {i : Nat} (c : Cursor l s i) : State :=
  {s with cpu := c.cpu}

structure Prefix {l : Load .linuxRV} {s : State} {i j : Nat} (c : Cursor l s i)
    (d : Cursor l s j) (events : List Observation) : Prop where
  steps : ∀ {rest out}, Steps l.actualEntry (returnAddress l) d.state rest out →
    Steps l.actualEntry (returnAddress l) c.state (events ++ rest) out

theorem Prefix.trans {l : Load .linuxRV} {s : State} {i j k : Nat}
    {a : Cursor l s i} {b : Cursor l s j} {c : Cursor l s k} {xs ys : List Observation}
    (ab : Prefix a b xs) (bc : Prefix b c ys) : Prefix a c (xs ++ ys) := by
  constructor
  intro rest out h
  rw [List.append_assoc]
  exact ab.steps (bc.steps h)

def Cursor.stage {l : Load .linuxRV} {s : State} {i : Nat} (c : Cursor l s i)
    (n : Nat) : RAMMachine := put c.cpu .nextPC (atOffset l.actualEntry (i+n))

theorem Cursor.stageFrame {l : Load .linuxRV} {s : State} {i : Nat} (c : Cursor l s i)
    (n : Nat) : ResidentFrame s.footprint s.cpu (c.stage n) :=
  nextStageFrame _ _ _ _ c.frame

theorem Cursor.stageComplete {l : Load .linuxRV} {s : State} {i : Nat} (c : Cursor l s i)
    (n : Nat) : Complete (c.stage n) := c.complete.put _ _ _

def Cursor.advance {l : Load .linuxRV} {s : State} {i : Nat} (_ : Cursor l s i)
    (j : Nat) (after : RAMMachine) (h : Complete after)
    (frame : ResidentFrame s.footprint s.cpu after) : Cursor l s j :=
  ⟨put after .PC (atOffset l.actualEntry j), read_put _ _ _, h.put _ _ _,
    resident_trans frame (resident_put _ _ _ _ (by simp [ScratchRegister]))⟩

theorem Cursor.step {l : Load .linuxRV} {s : State} {i : Nat} (c : Cursor l s i)
    (entry : Loaded l s) (hi : i ∈ offsets) (n : Nat) (ins : instruction)
    (decoded : expandedAt i = some (n, ins))
    (effect : (execute ins).run (c.stage n) = .ok (.Retire_Success ()) after)
    (next : after.regs.get? .nextPC = some (atOffset l.actualEntry j))
    (expanded : expand ins = ins) (h : Complete after)
    (framed : ResidentFrame s.footprint s.cpu after) :
    Prefix c (c.advance j after h framed) [observe c.cpu (atOffset l.actualEntry i) i n] := by
  have execution := effect
  change (execute ins).run (put c.cpu .nextPC (atOffset l.actualEntry (i+n))) = _ at execution
  rw [← sumOffset] at execution
  obtain ⟨raw, fetched, retired⟩ :=
    siteRetires entry c.frame i hi c.pc n ins decoded execution next expanded
  constructor
  intro _ _ remaining
  exact Steps.step (s := c.state) (live := (c.advance j after h framed).cpu) hi c.pc (siteAway entry i hi) fetched retired remaining


inductive Imm where
  | add | and | or

def Imm.op : Imm → iop
  | .add => .ADDI | .and => .ANDI | .or => .ORI

def Imm.value : Imm → Word → Word → Word
  | .add => (· + ·) | .and => (· &&& ·) | .or => (· ||| ·)

theorem executeImm (kind : Imm) (a : BitVec 12) (r : Option G) (d : G)
    (cpu : RAMMachine) (h : Complete cpu) :
    (execute_ITYPE a (srcIndex r) (.Regidx d.index) kind.op).run cpu =
      .ok (.Retire_Success ()) (d.set cpu (kind.value (srcValue cpu r) (sign_extend a))) := by
  cases kind <;>
    simp [Imm.op, Imm.value, execute_ITYPE, Quic.RISCV64.LinuxRAM.run_map, readSource _ _ h, G.write,
      RETIRE_SUCCESS] <;> rfl

def Cursor.writeStage {l : Load .linuxRV} {s : State} {i : Nat} (c : Cursor l s i)
    (n : Nat) (d : G) (v : Word) : Cursor l s (i+n) :=
  c.advance (i+n) (d.set (c.stage n) v)
    ((c.stageComplete n).put _ _ _) (resident_trans (c.stageFrame n) (d.setFrame _ _ _))

theorem Cursor.writeStep {l : Load .linuxRV} {s : State} {i : Nat} (c : Cursor l s i)
    (entry : Loaded l s) (hi : i ∈ offsets) (n : Nat) (ins : instruction) (d : G) (v : Word)
    (decoded : expandedAt i = some (n, ins))
    (expanded : expand ins = ins)
    (effect : (execute ins).run (c.stage n) = .ok (.Retire_Success ()) (d.set (c.stage n) v)) :
    Prefix c (c.writeStage n d v) [observe c.cpu (atOffset l.actualEntry i) i n] := by
  apply c.step entry hi n ins decoded effect _ expanded
  unfold G.set Cursor.stage
  rw [read_put_other _ _ _ _ (by cases d <;> decide), read_put]

theorem Cursor.imm {l : Load .linuxRV} {s : State} {i : Nat} (c : Cursor l s i)
    (entry : Loaded l s) (hi : i ∈ offsets) (n : Nat) (kind : Imm) (a : BitVec 12)
    (r : Option G) (d : G)
    (decoded : expandedAt i = some (n, .ITYPE (a, srcIndex r, .Regidx d.index, kind.op))) :
    Prefix c (c.writeStage n d (kind.value (srcValue c.cpu r) (sign_extend a)))
      [observe c.cpu (atOffset l.actualEntry i) i n] := by
  apply c.writeStep entry hi n _ d _ decoded rfl
  change (execute_ITYPE a (srcIndex r) (.Regidx d.index) kind.op).run (c.stage n) = _
  rw [executeImm kind a r d _ (c.stageComplete n)]
  congr 3
  cases r with
  | none => rfl
  | some g => exact g.getNextPC _ _


def Cursor.branchStage {l : Load .linuxRV} {s : State} {i : Nat} (c : Cursor l s i)
    (n j : Nat) (taken : Bool) : Cursor l s (if taken then j else i+n) :=
  match taken with
  | true => c.advance j (put (c.stage n) .nextPC (atOffset l.actualEntry j))
      ((c.stageComplete n).put _ _ _) (nextStageFrame _ _ _ _ (c.stageFrame n))
  | false => c.advance (i+n) (c.stage n) (c.stageComplete n) (c.stageFrame n)

theorem Cursor.branch {l : Load .linuxRV} {s : State} {i : Nat} (c : Cursor l s i)
    (entry : Loaded l s) (hi : i ∈ offsets) (n dest : Nat) (hd : dest ∈ offsets)
    (neg taken : Bool) (a : BitVec 13) (r q : Option G)
    (displacement : atOffset l.actualEntry i + sign_extend a = atOffset l.actualEntry dest)
    (comparison : (((srcValue c.cpu r == srcValue c.cpu q) != neg) : Bool) = taken)
    (decoded : expandedAt i = some (n, .BTYPE (a, srcIndex q, srcIndex r,
      if neg then .BNE else .BEQ))) :
    Prefix c (c.branchStage n dest taken)
      [observe c.cpu (atOffset l.actualEntry i) i n] := by
  let stage := c.stage n
  have eq : ∀ g, srcValue stage g = srcValue c.cpu g := by
    intro g
    cases g with
    | none => rfl
    | some g => exact g.getNextPC _ _
  have atPC : stage.regs.get? .PC = some (atOffset l.actualEntry i) := by
    unfold stage Cursor.stage
    rw [read_put_other _ _ _ _ (by decide)]
    exact c.pc
  have compressed := zca_of_frame (c.stageFrame n).protectedFrame entry.misa
  have aligned : Sail.BitVec.access (atOffset l.actualEntry i + sign_extend a) 0 = 0#1 := by
    rw [displacement]
    exact siteAligned entry dest hd
  have jump := permit_jump stage _ aligned compressed
  have next : stage.regs.get? .nextPC = some (atOffset l.actualEntry (i+n)) := read_put _ _ _
  have left := readSource r stage (c.stageComplete n)
  have right := readSource q stage (c.stageComplete n)
  rw [eq] at left right
  rw [displacement] at jump
  cases neg <;> cases taken <;> rcases Classical.em (srcValue c.cpu r = srcValue c.cpu q) with he | he <;>
    simp [he] at comparison <;> simp only [Cursor.branchStage]
  all_goals
    first
    | apply c.step entry hi n _ decoded _ (read_put _ _ _) rfl
    | apply c.step entry hi n _ decoded _ next rfl
    first | change (execute_BTYPE a (srcIndex q) (srcIndex r) .BEQ).run stage = _ | change (execute_BTYPE a (srcIndex q) (srcIndex r) .BNE).run stage = _
    simp [execute_BTYPE, left, right, run_read stage _ _ atPC, displacement, jump, he,
      RETIRE_SUCCESS] <;> rfl

open Sail.ConcurrencyInterfaceV1.PreSail

private theorem executeStore (s t : RAMMachine) (src dst : regidx) (imm : BitVec 12) (data : Word)
    (read : (rX_bits src).run s = .ok data s)
    (write : (vmem_write dst (sign_extend (m := 64) imm) 8 data (.Store .Data)
      false false false).run s = .ok (.Ok true) t) :
    (execute_STORE imm src dst 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = data := by
    change (data.extractLsb' 0 64).setWidth 64 = data
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

theorem storeMapped (s : RAMMachine) (src base : regidx)
    (imm : BitVec 12) (ptr physical data : Word)
    (pointer : (rX_bits base).run s = .ok ptr s)
    (source : (rX_bits src).run s = .ok data s)
    (lease : OrdinaryWordWrite s (ptr + sign_extend (m := 64) imm) physical)
    (aligned : (ptr + sign_extend (m := 64) imm).toNat % 8 = 0) :
    (execute_STORE imm src base 8).run s = .ok (.Retire_Success ()) (patchWord s physical data) := by
  have unm := lease.unmasked
  have writes := virtualWordWrite lease aligned data
  have access : (vmem_write base (sign_extend (m := 64) imm) 8 data (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical data) := by
    simp only [EStateM.run] at pointer unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, pointer, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  exact executeStore s _ src base imm data source access

theorem patchRegs (m : RAMMachine) (p w : Word) : (patchWord m p w).regs = m.regs := by
  unfold patchWord
  generalize List.range 8 = bytes
  induction bytes generalizing m with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, ih]; rfl


def loadAddress (cpu : RAMMachine) (base : G) (a : BitVec 12) : Word :=
  base.get cpu + sign_extend a

def loadResult (s : State) (cpu : RAMMachine) (ptr : Word) (byte : Bool) : Word :=
  if byte then (mappedBytes (view s cpu) ptr 1).zeroExtend 64
  else mappedBytes (view s cpu) ptr 8

theorem Cursor.load {l : Load .linuxRV} {s : State} {i : Nat} (c : Cursor l s i)
    (entry : Loaded l s) (hi : i ∈ offsets) (n : Nat) (a : BitVec 12) (b d : G) (byte : Bool)
    (scope : readScope (key l s) (loadAddress c.cpu b a) (if byte then 1 else 8))
    (align : (loadAddress c.cpu b a).toNat % (if byte then 1 else 8) = 0)
    (decoded : expandedAt i = some (n, .LOAD (a, .Regidx b.index, .Regidx d.index,
      byte, if byte then 1 else 8))) :
    Prefix c (c.writeStage n d (loadResult s c.cpu (loadAddress c.cpu b a) byte))
      [observe c.cpu (atOffset l.actualEntry i) i n] := by
  let stage := c.stage n
  have framed := c.stageFrame n
  have dst : b.get stage + sign_extend a = loadAddress c.cpu b a := by
    unfold loadAddress stage Cursor.stage
    rw [b.getNextPC]
  have src := b.read stage (c.stageComplete n)
  obtain ⟨status, old, mp⟩ := entry.mstatus
  have atStatus : stage.regs.get? .mstatus = some status := by
    rw [← framed.1 .mstatus (by simp [ScratchRegister])]
    exact old
  have user : stage.regs.get? .cur_privilege = some .User := by
    rw [← framed.1 .cur_privilege (by simp [ScratchRegister])]
    exact entry.user
  obtain ⟨mode, translation⟩ := entry.mode stage framed.1
  obtain ⟨ram, unmasked⟩ := entry.load stage framed _ _ scope
  rw [← dst] at ram unmasked align
  apply c.writeStep entry hi n _ d _ decoded rfl
  cases byte
  · have read := registerWordRead _ src unmasked status mode atStatus mp user translation ram align
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run stage = .ok () stage := rfl
    change (execute_LOAD a (.Regidx b.index) (.Regidx d.index) false 8).run stage = _
    simp only [execute_LOAD, run_bind, width]
    erw [read]
    have signed : ∀ data : Word, extend_value false data = data := by
      intro data
      simp [extend_value, sign_extend, Sail.BitVec.signExtend]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run stage = _
    rw [signed, run_bind, d.write, dst]
    rfl
  · have read := registerWidth1Read _ src unmasked status mode atStatus mp user translation ram align
    have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run stage = .ok () stage := rfl
    change (execute_LOAD a (.Regidx b.index) (.Regidx d.index) true 1).run stage = _
    simp only [execute_LOAD, run_bind, width]
    erw [read]
    change (wX_bits _ ((mappedBytes (view s stage) (b.get stage + sign_extend a) 1).zeroExtend 64)
      >>= fun _ => pure RETIRE_SUCCESS).run stage = _
    rw [run_bind, d.write, dst]
    rfl


def Cursor.storeStage {l : Load .linuxRV} {s : State} {i : Nat} (c : Cursor l s i)
    (n : Nat) (p v : Word) (safe : ∀ j < 8, ¬ s.footprint (atOffset p j).toNat) :
    Cursor l s (i+n) :=
  c.advance (i+n) (patchWord (c.stage n) p v)
    (by intro g; rw [patchRegs]; exact c.stageComplete n g)
    (resident_trans (c.stageFrame n) (resident_patchWord _ _ _ _ safe))

theorem Cursor.store {l : Load .linuxRV} {s : State} {i : Nat} (c : Cursor l s i)
    (entry : Loaded l s) (hi : i ∈ offsets) (n : Nat) (a : BitVec 12) (b : G) (r : Option G)
    (field : Nat) (owned : field ∈ (fields (readConnection (read s) (key l s).conn)).map Prod.fst)
    (address : loadAddress c.cpu b a = atOffset (key l s).conn field)
    (align : (loadAddress c.cpu b a).toNat % 8 = 0)
    (decoded : expandedAt i = some (n, .STORE (a, srcIndex r, .Regidx b.index, 8))) :
    Prefix c (c.storeStage n (s.physical (atOffset (key l s).conn field)) (srcValue c.cpu r)
      (fun j hj => (entry.storeLayout field owned j hj).2))
      [observe c.cpu (atOffset l.actualEntry i) i n] := by
  let stage := c.stage n
  let p := s.physical (atOffset (key l s).conn field)
  have dst : b.get stage + sign_extend a = loadAddress c.cpu b a := by
    unfold loadAddress stage Cursor.stage
    rw [b.getNextPC]
  have source := readSource r stage (c.stageComplete n)
  have eq : srcValue stage r = srcValue c.cpu r := by
    cases r with
    | none => rfl
    | some g => exact g.getNextPC _ _
  rw [eq] at source
  have access : OrdinaryWordWrite stage (atOffset (key l s).conn field) p :=
    entry.store stage (c.stageFrame n) field owned
  rw [← dst] at align
  have h : b.get stage + sign_extend a = atOffset (key l s).conn field := dst.trans address
  rw [← h] at access
  have effect := storeMapped stage (srcIndex r) (.Regidx b.index) a (b.get stage) p
    (srcValue c.cpu r) (b.read stage (c.stageComplete n)) source access align
  apply c.step entry hi n _ decoded effect _ rfl
  rw [patchRegs]
  exact read_put _ _ _

@[simp] theorem Cursor.getWriteSelf {l : Load .linuxRV} {s : State} {i : Nat} (c : Cursor l s i)
    (n : Nat) (g : G) (v : Word) : g.get (c.writeStage n g v).cpu = v := by
  exact (g.getPC _ _).trans (g.getSet _ _)

@[simp] theorem Cursor.getWriteOther {l : Load .linuxRV} {s : State} {i : Nat} (c : Cursor l s i)
    (n : Nat) (g q : G) (neq : g ≠ q) (v : Word) :
    g.get (c.writeStage n q v).cpu = g.get c.cpu := by
  exact (g.getPC _ _).trans ((g.getOther _ _ _ neq).trans (g.getNextPC _ _))

@[simp] theorem Cursor.getBranch {l : Load .linuxRV} {s : State} {i : Nat} (c : Cursor l s i)
    (n j : Nat) (g : G) (taken : Bool) : g.get (c.branchStage n j taken).cpu = g.get c.cpu := by
  cases taken
  · exact (g.getPC _ _).trans (g.getNextPC _ _)
  · exact (g.getPC _ _).trans ((g.getNextPC _ _).trans (g.getNextPC _ _))

@[simp] theorem Cursor.getStore {l : Load .linuxRV} {s : State} {i : Nat} (c : Cursor l s i)
    (n : Nat) (g : G) (p v : Word) (safe : _) : g.get (c.storeStage n p v safe).cpu = g.get c.cpu := by
  rw [show (c.storeStage n p v safe).cpu = put (patchWord (c.stage n) p v) .PC _ from rfl,
    g.getPC]
  have same : g.get (patchWord (c.stage n) p v) = g.get (c.stage n) := by
    unfold G.get
    rw [patchRegs]
  rw [same]
  exact g.getNextPC _ _


theorem Cursor.orStep {l : Load .linuxRV} {s : State} {i : Nat} (c : Cursor l s i)
    (entry : Loaded l s) (hi : i ∈ offsets) (n : Nat) (r q d : G)
    (decoded : expandedAt i = some (n, .RTYPE (.Regidx q.index, .Regidx r.index, .Regidx d.index, .OR))) :
    Prefix c (c.writeStage n d (r.get c.cpu ||| q.get c.cpu))
      [observe c.cpu (atOffset l.actualEntry i) i n] := by
  apply c.writeStep entry hi n _ d _ decoded rfl
  let stage := c.stage n
  have hr := r.read stage (c.stageComplete n)
  have hq := q.read stage (c.stageComplete n)
  rw [show r.get stage = r.get c.cpu from r.getNextPC _ _] at hr
  rw [show q.get stage = q.get c.cpu from q.getNextPC _ _] at hq
  change (execute_RTYPE (.Regidx q.index) (.Regidx r.index) (.Regidx d.index) .OR).run stage = _
  simp [execute_RTYPE, hr, hq, Quic.RISCV64.LinuxRAM.run_map, G.write, RETIRE_SUCCESS] <;> rfl

theorem Cursor.shift {l : Load .linuxRV} {s : State} {i : Nat} (c : Cursor l s i)
    (entry : Loaded l s) (hi : i ∈ offsets) (n : Nat) (r d : G)
    (decoded : expandedAt i = some (n, .SHIFTIOP (11, .Regidx r.index, .Regidx d.index, .SRLI))) :
    Prefix c (c.writeStage n d (r.get c.cpu >>> (11 : Nat)))
      [observe c.cpu (atOffset l.actualEntry i) i n] := by
  apply c.writeStep entry hi n _ d _ decoded rfl
  let stage := c.stage n
  have hr := r.read stage (c.stageComplete n)
  rw [show r.get stage = r.get c.cpu from r.getNextPC _ _] at hr
  change (execute_SHIFTIOP 11 (.Regidx r.index) (.Regidx d.index) .SRLI).run stage = _
  simp [execute_SHIFTIOP, hr, Quic.RISCV64.LinuxRAM.run_map, G.write, RETIRE_SUCCESS] <;> rfl

end Quic.OnVN.RISCV64
