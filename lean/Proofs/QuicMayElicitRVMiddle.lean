import Proofs.QuicMayElicitRVPrefix
import Expected.QuicMayElicitRVMiddle
import Proofs.QuicMayElicitRVFetch
import Proofs.QuicMayElicit
import Proofs.RISCV64StableRAM

noncomputable section
namespace Quic.MayElicit.RVImage

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private inductive R where
  | x2 | x5 | x6 | x7 | x10 | x11 | x12 | x13 | x14 | x28 | x29 | x31
  deriving DecidableEq

private def R.index : R → regidx
  | .x2 => .Regidx 2
  | .x5 => .Regidx 5
  | .x6 => .Regidx 6
  | .x7 => .Regidx 7
  | .x10 => .Regidx 10
  | .x11 => .Regidx 11
  | .x12 => .Regidx 12
  | .x13 => .Regidx 13
  | .x14 => .Regidx 14
  | .x28 => .Regidx 28
  | .x29 => .Regidx 29
  | .x31 => .Regidx 31

private def R.reg : R → Register
  | .x2 => .x2
  | .x5 => .x5
  | .x6 => .x6
  | .x7 => .x7
  | .x10 => .x10
  | .x11 => .x11
  | .x12 => .x12
  | .x13 => .x13
  | .x14 => .x14
  | .x28 => .x28
  | .x29 => .x29
  | .x31 => .x31

private def R.value (r : R) (v : Address) : RegisterType r.reg :=
  match r with
  | .x2 => v
  | .x5 => v
  | .x6 => v
  | .x7 => v
  | .x10 => v
  | .x11 => v
  | .x12 => v
  | .x13 => v
  | .x14 => v
  | .x28 => v
  | .x29 => v
  | .x31 => v

private abbrev File := R → Option Address

private def Matches (s : RAMMachine) (f : File) : Prop :=
  ∀ r v, f r = some v → s.regs.get? r.reg = some (r.value v)

private def update (f : File) (r : R) (v : Address) : File :=
  fun q => if q = r then some v else f q

private def StateAt (m : Resume) (n off : Nat) (f : File) : Prop :=
  ∃ s, (suffixSteps n).run m.start = .ok true s ∧ Preserved m s ∧
    s.regs.get? .PC = some (atOffset off) ∧ Matches s f

variable {m : Resume} {s : RAMMachine} {f : File} {n off : Nat}

private theorem keep (h : Preserved m s) (r : Register) (v : RegisterType r)
    (allowed : r ∈ scratch) : Preserved m (put s r v) := by
  refine ⟨?_, h.2⟩
  intro q hq
  have ne : q ≠ r := fun eq => hq (eq.symm ▸ allowed)
  exact (read_put_other _ _ _ _ ne).trans (h.1 q hq)

private theorem filePC (h : Matches s f) (r : Register) (v : RegisterType r)
    (ok : r = .PC ∨ r = .nextPC) : Matches (put s r v) f := by
  intro q a ha
  have ne : q.reg ≠ r := by rcases ok with rfl | rfl <;> cases q <;> decide
  exact (read_put_other _ _ _ _ ne).trans (h q a ha)

private theorem record (h : Matches s f) (r : R) (v : Address) :
    Matches (put s r.reg (r.value v)) (update f r v) := by
  intro q a ha
  unfold update at ha
  by_cases eq : q = r
  · subst q
    simp only [if_true, Option.some.injEq] at ha
    subst a
    exact read_put _ _ _
  · have ne : q.reg ≠ r.reg := by cases q <;> cases r <;> first | decide | exact False.elim (eq rfl)
    rw [if_neg eq] at ha
    exact (read_put_other _ _ _ _ ne).trans (h _ _ ha)

private theorem fromReg (h : Matches s f) (r : R) (v : Address) (he : f r = some v) :
    (rX_bits r.index).run s = .ok v s := by
  have data := run_read s r.reg (r.value v) (h r v he)
  cases r <;> simp only [R.value, R.reg] at data <;>
    simpa [R.index, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using data

private theorem writeReg (s : RAMMachine) (r : R) (v : Address) :
    (wX_bits r.index v).run s = .ok () (put s r.reg (r.value v)) := by
  cases r <;> rfl

private theorem cpu (e : MiddleEntry m) (h : Preserved m s) :
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s := by
  have isa := (h.1 .misa (by decide)).trans e.isa
  have user := (h.1 .cur_privilege (by decide)).trans e.user
  have sup := (h.1 .senvcfg (by decide)).trans e.supervisor
  have mach := (h.1 .menvcfg (by decide)).trans e.machine
  exact ⟨zca_enabled s isa, landing_pads_disabled s user (user_landing_disabled s isa sup mach)⟩

private def width (off : Nat) : Nat := if isRVC (halfword off) then 2 else 4

private theorem retireAt {t : RAMMachine} (e : MiddleEntry m) (h : Preserved m s)
    (site : Site) (inside : site ∈ sites) (lo : 20 ≤ site.offset) (hi : site.offset < 124)
    (even : Sail.BitVec.access (atOffset site.offset) 0 = 0#1)
    (pc : s.regs.get? .PC = some (atOffset site.offset)) (target : Address)
    (eff : (executeSuffix site.decoded).run
      (put s .nextPC (atOffset site.offset + BitVec.ofNat 64 (width site.offset))) =
        .ok (.Retire_Success ()) t)
    (next : t.regs.get? .nextPC = some target) :
    (retireFetched executeSuffix).run s = .ok true (put t .PC target) := by
  obtain ⟨zca, landing⟩ := cpu e h
  have fetched := fetch_from_mapping _ _ _ pc even zca
    (initialFetchGranules_to_fetchGranules (e.code s h site inside lo hi))
  have dec := decode_equal s site inside zca landing
  unfold decode at dec
  unfold width at eff
  by_cases small : isRVC (halfword site.offset) = true
  · rw [if_pos small] at fetched dec eff
    exact retire_compressed executeSuffix _ _ _ _ pc fetched dec eff next
  · rw [if_neg small] at fetched dec eff
    exact retire_base executeSuffix _ _ _ _ pc fetched dec eff next

private def Here (off dest : Nat) (inst : instruction) : Prop :=
  (∃ enc, (⟨off, enc, inst⟩ : Site) ∈ sites) ∧
  20 ≤ off ∧ off < 124 ∧ Sail.BitVec.access (atOffset off) 0 = 0#1 ∧
  atOffset off + BitVec.ofNat 64 (width off) = atOffset dest

private theorem stepReg (e : MiddleEntry m) (p : StateAt m n off f) (dest : Nat)
    (inst : instruction) (here : Here off dest inst) (dst : R) (v : Address)
    (ok : dst.reg ∈ scratch)
    (effect : ∀ s, Preserved m s → Matches s f →
      (executeSuffix inst).run s = .ok (.Retire_Success ()) (put s dst.reg (dst.value v))) :
    StateAt m (n + 1) dest (update f dst v) := by
  obtain ⟨s, run, frame, pc, file⟩ := p
  obtain ⟨⟨enc, inside⟩, lo, hi, even, plus⟩ := here
  let stage := put s .nextPC (atOffset dest)
  let after := put stage dst.reg (dst.value v)
  have initial : Preserved m stage := keep frame _ _ (by decide)
  have beginFile : Matches stage f := filePC file _ _ (by simp)
  have next : after.regs.get? .nextPC = some (atOffset dest) :=
    (read_put_other _ _ _ _ (show Register.nextPC ≠ dst.reg by cases dst <;> decide)).trans
      (read_put _ _ _)
  have retired := retireAt e frame ⟨off, enc, inst⟩ inside lo hi even pc (atOffset dest)
    (by dsimp only; rw [plus]; exact effect stage initial beginFile) next
  refine ⟨_, ?_, keep (keep initial _ _ ok) .PC (atOffset dest) (by decide),
    read_put _ _ _, filePC (record beginFile dst v) _ _ (by simp)⟩
  rw [suffixSteps, run_bind, run]
  exact retired

private theorem load (e : MiddleEntry m) (p : StateAt m n off f) (dest : Nat)
    (inst : instruction) (here : Here off dest inst) (src dst : R) (imm : BitVec 12)
    (kind : executeSuffix inst = execute_LOAD imm src.index dst.index false 8)
    (ok : dst.reg ∈ scratch) (v a : Address) (reg : f src = some v)
    (address : v + sign_extend (m := 64) imm = a) (allowed : a ∈ readSites m) :
    StateAt m (n + 1) dest (update f dst (word m a)) := by
  apply stepReg e p dest inst here dst _ ok
  intro s h file
  have grant := e.reads s h a allowed
  obtain ⟨bits, status, mp⟩ := grant.mstatus
  obtain ⟨mode, translation⟩ := grant.mode
  have user := (h.1 .cur_privilege (by decide)).trans e.user
  have read : (vmem_read src.index (sign_extend (m := 64) imm) 8 (.Load .Data)
      false false false).run s = .ok (.Ok (word m a)) s := by
    rw [← address]
    apply registerWordRead src.index (fromReg file src v reg) _ bits mode status mp user translation
    all_goals rw [address]
    · exact grant.access
    · exact e.aligned a allowed
    · exact grant.unmasked
  have assertion : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [kind, execute_LOAD, run_bind, assertion]
  erw [read]
  change (wX_bits _ (extend_value false (word m a)) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [show extend_value (k_n := 64) false (word m a) = word m a by
    simp [extend_value, sign_extend, Sail.BitVec.signExtend]]
  simp only [run_bind, writeReg, run_pure]
  rfl

private def toWord (x y : Address) := flagWord (x.ult y)

private theorem less (x y : Address) :
    zero_extend (m := 64) (bool_to_bit (zopz0zI_u x y)) = toWord x y := by
  by_cases h : x.toNat < y.toNat <;>
    simp [toWord, flagWord, BitVec.ult, zopz0zI_u, Sail.BitVec.toNatInt, bool_to_bit, h] <;> rfl

private theorem initial (e : MiddleEntry m) :
    StateAt m 0 20 (fun r => if r = .x2 then some m.sp else none) := by
  refine ⟨m.start, rfl, ⟨fun _ _ => rfl, rfl⟩, e.pc, ?_⟩
  intro r v hv
  dsimp only at hv
  split at hv
  · subst r
    cases hv
    exact e.sp
  · contradiction

private def immediate (op : iop) (x y : Address) :=
  match op with
  | .ADDI => x + y
  | .SLTIU => toWord x y
  | .ANDI => x &&& y
  | .XORI => x ^^^ y
  | _ => 0

private theorem immStep (e : MiddleEntry m) (p : StateAt m n off f) (dest : Nat)
    (op : iop) (imm : BitVec 12) (src dst : R)
    (here : Here off dest (.ITYPE (imm, src.index, dst.index, op)))
    (supported : op = .ADDI ∨ op = .SLTIU ∨ op = .ANDI ∨ op = .XORI)
    (ok : dst.reg ∈ scratch) (x : Address) (hx : f src = some x) :
    StateAt m (n + 1) dest (update f dst (immediate op x (sign_extend (m := 64) imm))) := by
  apply stepReg e p dest _ here dst _ ok
  intro s _ file
  have source := fromReg file src x hx
  rcases supported with rfl | rfl | rfl | rfl <;>
    simp only [executeSuffix, execute_ITYPE, run_bind, run_pure, source, less, writeReg, immediate] <;> rfl

private def binary (op : rop) (x y : Address) :=
  match op with
  | .SLTU => toWord x y
  | .AND => x &&& y
  | .OR => x ||| y
  | _ => 0

private theorem binStep (e : MiddleEntry m) (p : StateAt m n off f) (dest : Nat)
    (op : rop) (lhs rhs dst : R) (here : Here off dest (.RTYPE (rhs.index, lhs.index, dst.index, op)))
    (supported : op = .SLTU ∨ op = .AND ∨ op = .OR)
    (ok : dst.reg ∈ scratch) (x y : Address) (hx : f lhs = some x) (hy : f rhs = some y) :
    StateAt m (n + 1) dest (update f dst (binary op x y)) := by
  apply stepReg e p dest _ here dst _ ok
  intro s _ file
  have left := fromReg file lhs x hx
  have right := fromReg file rhs y hy
  rcases supported with rfl | rfl | rfl <;>
    simp only [executeSuffix, execute_RTYPE, run_bind, run_pure, left, right, less, writeReg, binary] <;> rfl

private theorem snez (e : MiddleEntry m) (p : StateAt m n 70 f)
    (here : Here 70 74 (.RTYPE (R.x6.index, .Regidx 0, R.x6.index, .SLTU)))
    (x : Address) (hx : f .x6 = some x) :
    StateAt m (n + 1) 74 (update f .x6 (toWord 0 x)) := by
  apply stepReg e p 74 _ here .x6 _ (by decide)
  intro s _ file
  have right := fromReg file .x6 x hx
  have left : (rX_bits (.Regidx 0)).run s = .ok 0 s := rfl
  simp only [executeSuffix, execute_RTYPE, run_bind, run_pure, left, right, less, writeReg]
  rfl

local macro "at_site " i:num : tactic =>
  `(tactic| exact ⟨⟨_, List.getElem_mem (l := sites) (n := $i) (by decide)⟩,
    by decide, by decide, by decide +kernel, by decide +kernel⟩)

private def raw (m : Resume) : Address :=
  let refs := toWord (word m (spill m 8 + 8)) 6 ||| toWord (word m (spill m 24)) 1
  let flags := (word m (spill m 8) &&& 2) ||| (word m (spill m 16) &&& 8)
  let flight := word m (spill m 0 + 2224)
  let window := word m (spill m 0 + 2232)
  let sum := flight + 1200
  let room := (toWord sum flight ||| toWord window sum) ^^^ 1
  (refs &&& (toWord 0 flags ||| room)) &&& spill m 40

open Resources Contract

private theorem compute (e : MiddleEntry m) :
    (suffixObs m.start).take 29 = expectedBlock (resumeKey m) (rvSuffix.take 29) ∧
    ∃ t, (suffixSteps 29).run m.start = .ok true t ∧ Preserved m t ∧
      t.regs.get? .PC = some (atOffset 124) ∧ t.regs.get? .x14 = some (spill m 32) ∧
      t.regs.get? .x5 = some (raw m) := by
  have h0 := initial e
  have h1 := load e h0 22 (.C_LDSP (0, .Regidx 10)) (by at_site 9)
    .x2 .x10 0 rfl (by decide) m.sp (m.sp + 0) rfl rfl
    (by simp [readSites])
  have h2 := load e h1 24 (.C_LDSP (1, .Regidx 11)) (by at_site 10)
    .x2 .x11 8 rfl (by decide) m.sp (m.sp + 8) rfl rfl
    (by simp [readSites])
  have h3 := load e h2 26 (.C_LDSP (2, .Regidx 12)) (by at_site 11)
    .x2 .x12 16 rfl (by decide) m.sp (m.sp + 16) rfl rfl
    (by simp [readSites])
  have h4 := load e h3 28 (.C_LDSP (3, .Regidx 13)) (by at_site 12)
    .x2 .x13 24 rfl (by decide) m.sp (m.sp + 24) rfl rfl
    (by simp [readSites])
  have h5 := load e h4 30 (.C_LDSP (4, .Regidx 14)) (by at_site 13)
    .x2 .x14 32 rfl (by decide) m.sp (m.sp + 32) rfl rfl
    (by simp [readSites])
  have h6 := load e h5 34 (.LOAD (8, .Regidx 11, .Regidx 5, false, 8)) (by at_site 14)
    .x11 .x5 8 rfl (by decide) (spill m 8) (spill m 8 + 8) rfl rfl
    (by simp [readSites])
  have h7 := immStep e h6 38 .SLTIU 6 .x5 .x5 (by at_site 15) (by simp) (by decide) _ rfl
  have h8 := load e h7 42 (.LOAD (0, .Regidx 13, .Regidx 6, false, 8)) (by at_site 16)
    .x13 .x6 0 rfl (by decide) (spill m 24) (spill m 24) rfl (by change _ + 0#64 = _; simp)
    (by simp [readSites])
  have h9 := immStep e h8 46 .SLTIU 1 .x6 .x6 (by at_site 17) (by simp) (by decide) _ rfl
  have h10 := binStep e h9 50 .OR .x5 .x6 .x5 (by at_site 18) (by simp) (by decide) _ _ rfl rfl
  have h11 := load e h10 54 (.LOAD (0, .Regidx 11, .Regidx 6, false, 8)) (by at_site 19)
    .x11 .x6 0 rfl (by decide) (spill m 8) (spill m 8) rfl (by change _ + 0#64 = _; simp)
    (by simp [readSites])
  have h12 := immStep e h11 58 .ANDI 2 .x6 .x6 (by at_site 20) (by simp) (by decide) _ rfl
  have h13 := load e h12 62 (.LOAD (0, .Regidx 12, .Regidx 7, false, 8)) (by at_site 21)
    .x12 .x7 0 rfl (by decide) (spill m 16) (spill m 16) rfl (by change _ + 0#64 = _; simp)
    (by simp [readSites])
  have h14 := immStep e h13 66 .ANDI 8 .x7 .x7 (by at_site 22) (by simp) (by decide) _ rfl
  have h15 := binStep e h14 70 .OR .x6 .x7 .x6 (by at_site 23) (by simp) (by decide) _ _ rfl rfl
  have h16 := snez e h15 (by at_site 24) _ rfl
  have h17 := immStep e h16 78 .ADDI 2047 .x10 .x31 (by at_site 25) (by simp) (by decide) _ rfl
  have h18 := load e h17 82 (.LOAD (177, .Regidx 31, .Regidx 7, false, 8)) (by at_site 26)
    .x31 .x7 177 rfl (by decide) (spill m 0 + 2047) (spill m 0 + 2224) rfl (by rw [BitVec.add_assoc]; rfl)
    (by simp [readSites])
  have h19 := immStep e h18 86 .ADDI 2047 .x10 .x31 (by at_site 27) (by simp) (by decide) _ rfl
  have h20 := load e h19 90 (.LOAD (185, .Regidx 31, .Regidx 28, false, 8)) (by at_site 28)
    .x31 .x28 185 rfl (by decide) (spill m 0 + 2047) (spill m 0 + 2232) rfl (by rw [BitVec.add_assoc]; rfl)
    (by simp [readSites])
  have h21 := immStep e h20 94 .ADDI 1200 .x7 .x29 (by at_site 29) (by simp) (by decide) _ rfl
  have h22 := binStep e h21 98 .SLTU .x29 .x7 .x7 (by at_site 30) (by simp) (by decide) _ _ rfl rfl
  have h23 := binStep e h22 102 .SLTU .x28 .x29 .x28 (by at_site 31) (by simp) (by decide) _ _ rfl rfl
  have h24 := binStep e h23 106 .OR .x7 .x28 .x7 (by at_site 32) (by simp) (by decide) _ _ rfl rfl
  have h25 := immStep e h24 110 .XORI 1 .x7 .x7 (by at_site 33) (by simp) (by decide) _ rfl
  have h26 := binStep e h25 114 .OR .x6 .x7 .x6 (by at_site 34) (by simp) (by decide) _ _ rfl rfl
  have h27 := binStep e h26 118 .AND .x5 .x6 .x5 (by at_site 35) (by simp) (by decide) _ _ rfl rfl
  have h28 := load e h27 120 (.C_LDSP (5, .Regidx 6)) (by at_site 36)
    .x2 .x6 40 rfl (by decide) m.sp (m.sp + 40) rfl rfl
    (by simp [readSites])
  have h29 := binStep e h28 124 .AND .x5 .x6 .x5 (by at_site 37) (by simp) (by decide) _ _ rfl rfl
  constructor
  case right =>
    obtain ⟨t, run, preserved, pc, matchesFile⟩ := h29
    exact ⟨t, run, preserved, pc, matchesFile .x14 (spill m 32) rfl, matchesFile .x5 (raw m) rfl⟩
  have atSite {n off : Nat} {f : File} (p : StateAt m n off f) (site : Site)
      (data : List Quic.Put24.Contract.Event)
      (access : ∀ s, Matches s f → operand s site.offset = some data) :
      sample suffixSteps m.start n site = some (
        if (atOffset off).toNat % 4 = 0 then ⟨.fetch, atOffset off, 4⟩ :: data
        else if site.encoding.bytes.length = 4 then
          ⟨.fetch, atOffset off, 2⟩ :: ⟨.fetch, atOffset off + 2, 2⟩ :: data
        else ⟨.fetch, atOffset off, 2⟩ :: data) := by
    obtain ⟨s, path, _, ip, file⟩ := p
    exact sample_at (run := suffixSteps) (n := n) path ip site (access s file)
  have v0 := atSite h0 sites[9] [⟨.read, m.sp + 0, 8⟩] (by
    intro s file
    have reg : s.regs.get? .x2 = some (m.sp) := file .x2 _ rfl
    change (s.regs.get? .x2).map _ = _
    rw [reg]
    rfl)
  have v1 := atSite h1 sites[10] [⟨.read, m.sp + 8, 8⟩] (by
    intro s file
    have reg : s.regs.get? .x2 = some (m.sp) := file .x2 _ rfl
    change (s.regs.get? .x2).map _ = _
    rw [reg]
    rfl)
  have v2 := atSite h2 sites[11] [⟨.read, m.sp + 16, 8⟩] (by
    intro s file
    have reg : s.regs.get? .x2 = some (m.sp) := file .x2 _ rfl
    change (s.regs.get? .x2).map _ = _
    rw [reg]
    rfl)
  have v3 := atSite h3 sites[12] [⟨.read, m.sp + 24, 8⟩] (by
    intro s file
    have reg : s.regs.get? .x2 = some (m.sp) := file .x2 _ rfl
    change (s.regs.get? .x2).map _ = _
    rw [reg]
    rfl)
  have v4 := atSite h4 sites[13] [⟨.read, m.sp + 32, 8⟩] (by
    intro s file
    have reg : s.regs.get? .x2 = some (m.sp) := file .x2 _ rfl
    change (s.regs.get? .x2).map _ = _
    rw [reg]
    rfl)
  have v5 := atSite h5 sites[14] [⟨.read, spill m 8 + 8, 8⟩] (by
    intro s file
    have reg : s.regs.get? .x11 = some (spill m 8) := file .x11 _ rfl
    change (s.regs.get? .x11).map _ = _
    rw [reg]
    rfl)
  have v6 := atSite h6 sites[15] [] (fun _ _ => rfl)
  have v7 := atSite h7 sites[16] [⟨.read, spill m 24 + 0, 8⟩] (by
    intro s file
    have reg : s.regs.get? .x13 = some (spill m 24) := file .x13 _ rfl
    change (s.regs.get? .x13).map _ = _
    rw [reg]
    rfl)
  have v8 := atSite h8 sites[17] [] (fun _ _ => rfl)
  have v9 := atSite h9 sites[18] [] (fun _ _ => rfl)
  have v10 := atSite h10 sites[19] [⟨.read, spill m 8 + 0, 8⟩] (by
    intro s file
    have reg : s.regs.get? .x11 = some (spill m 8) := file .x11 _ rfl
    change (s.regs.get? .x11).map _ = _
    rw [reg]
    rfl)
  have v11 := atSite h11 sites[20] [] (fun _ _ => rfl)
  have v12 := atSite h12 sites[21] [⟨.read, spill m 16 + 0, 8⟩] (by
    intro s file
    have reg : s.regs.get? .x12 = some (spill m 16) := file .x12 _ rfl
    change (s.regs.get? .x12).map _ = _
    rw [reg]
    rfl)
  have v13 := atSite h13 sites[22] [] (fun _ _ => rfl)
  have v14 := atSite h14 sites[23] [] (fun _ _ => rfl)
  have v15 := atSite h15 sites[24] [] (fun _ _ => rfl)
  have v16 := atSite h16 sites[25] [] (fun _ _ => rfl)
  have v17 := atSite h17 sites[26] [⟨.read, spill m 0 + 2224, 8⟩] (by
    intro s file
    have reg : s.regs.get? .x31 = some (spill m 0 + 2047) := file .x31 _ rfl
    change (s.regs.get? .x31).map _ = _
    rw [reg]
    change some [Quic.Put24.Contract.Event.mk .read (spill m 0 + 2047 + 177) 8] = _
    rw [BitVec.add_assoc]
    rfl)
  have v18 := atSite h18 sites[27] [] (fun _ _ => rfl)
  have v19 := atSite h19 sites[28] [⟨.read, spill m 0 + 2232, 8⟩] (by
    intro s file
    have reg : s.regs.get? .x31 = some (spill m 0 + 2047) := file .x31 _ rfl
    change (s.regs.get? .x31).map _ = _
    rw [reg]
    change some [Quic.Put24.Contract.Event.mk .read (spill m 0 + 2047 + 185) 8] = _
    rw [BitVec.add_assoc]
    rfl)
  have v20 := atSite h20 sites[29] [] (fun _ _ => rfl)
  have v21 := atSite h21 sites[30] [] (fun _ _ => rfl)
  have v22 := atSite h22 sites[31] [] (fun _ _ => rfl)
  have v23 := atSite h23 sites[32] [] (fun _ _ => rfl)
  have v24 := atSite h24 sites[33] [] (fun _ _ => rfl)
  have v25 := atSite h25 sites[34] [] (fun _ _ => rfl)
  have v26 := atSite h26 sites[35] [] (fun _ _ => rfl)
  have v27 := atSite h27 sites[36] [⟨.read, m.sp + 40, 8⟩] (by
    intro s file
    have reg : s.regs.get? .x2 = some (m.sp) := file .x2 _ rfl
    change (s.regs.get? .x2).map _ = _
    rw [reg]
    rfl)
  have v28 := atSite h28 sites[37] [] (fun _ _ => rfl)
  exact cons_eq v0 <|
    cons_eq v1 <|
    cons_eq v2 <|
    cons_eq v3 <|
    cons_eq v4 <|
    cons_eq v5 <|
    cons_eq v6 <|
    cons_eq v7 <|
    cons_eq v8 <|
    cons_eq v9 <|
    cons_eq v10 <|
    cons_eq v11 <|
    cons_eq v12 <|
    cons_eq v13 <|
    cons_eq v14 <|
    cons_eq v15 <|
    cons_eq v16 <|
    cons_eq v17 <|
    cons_eq v18 <|
    cons_eq v19 <|
    cons_eq v20 <|
    cons_eq v21 <|
    cons_eq v22 <|
    cons_eq v23 <|
    cons_eq v24 <|
    cons_eq v25 <|
    cons_eq v26 <|
    cons_eq v27 <|
    cons_eq v28 <| rfl

theorem middle_trace (e : MiddleEntry m) :
    (suffixObs m.start).take 29 = expectedBlock (resumeKey m) (rvSuffix.take 29) :=
  (compute e).1

private theorem zero (x : Address) : toWord x 1 = flagWord (x == 0) := by
  have eq : x.ult 1 = (x == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [BitVec.ult, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj]
    bv_omega
  exact congrArg flagWord eq

private theorem nonzero (x : Address) : toWord 0 x = flagWord (x != 0) := by
  have eq : BitVec.ult 0#64 x = (x != 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [BitVec.ult, decide_eq_true_eq, bne_iff_ne, Ne, ← BitVec.toNat_inj]
    bv_omega
  exact congrArg flagWord eq

private theorem invert (x y : Bool) :
    (flagWord x ||| flagWord y) ^^^ 1 = flagWord (!(x || y)) := by
  cases x <;> cases y <;> decide +kernel

private theorem agreement (m : Resume) :
    raw m = riscvGate (resumeInput m) (spill m 40) := by
  unfold raw
  dsimp only
  rw [zero, nonzero]
  unfold toWord
  rw [invert]
  rfl

theorem fetched_middle : MiddleExpected := by
  intro m e
  obtain ⟨t, run, preserved, pc, out, result⟩ := (compute e).2
  refine ⟨t, run, preserved, pc, out, ?_⟩
  intro ring
  rw [result, agreement, riscv_dataflow _ _ ring]

end Quic.MayElicit.RVImage
