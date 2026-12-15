import Expected.QuicShellSockaddrRISCV64
import Proofs.RISCV64WordRAM
import Proofs.QuicShellSockaddrRISCV64Decode
import Proofs.QuicShellSockaddrRISCV64RAM

noncomputable section

namespace Quic.ShellSockaddr.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM hiding Address
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.WordRAM

set_option maxRecDepth 20000
set_option maxHeartbeats 450000

private def atSite (base : Address) (offset : Nat) : Address := base + BitVec.ofNat 64 offset

private theorem patchFrame (footprint : Nat → Prop) (s : RAMMachine) (p : Address)
    (n : Nat) (value : BitVec (8 * n))
    (safe : ∀ i < n, ¬ footprint (p + BitVec.ofNat 64 i).toNat) :
    ProtectedFrame footprint s (patch s p (n := n) value) := by
  unfold patch
  have loop (m : RAMMachine) (list : List Nat) (fit : ∀ i ∈ list, i < n) :
      ProtectedFrame footprint m
        (List.foldl (fun acc i => patchRAM acc (p + BitVec.ofNat 64 i)
          (BitVec.extractLsb' (8 * i) 8 value)) m list) := by
    induction list generalizing m with
    | nil => exact frame_refl footprint m
    | cons i tail ih =>
      simp only [List.foldl_cons]
      apply frame_trans (frame_patch footprint m _ _ (safe i (fit i (by simp))))
      exact ih _ (fun j h => fit j (by simp [h]))
  exact loop s (List.range n) (fun _ h => List.mem_range.mp h)

private theorem fetchAt {c : Context} {family : Family} {t : RAMMachine} {off : Nat}
    (e : Entry c family) (f : ProtectedFrame c.footprint c.entry t)
    (site : off ∈ offsets) (pc : t.regs.get? .PC = some (atSite c.base off)) :
    (fetch ()).run t =
      .ok (if isRVC (halfword off) then .F_RVC (halfword off)
        else .F_Base (highHalf c.mapping c.base off ++ halfword off)) t := by
  obtain ⟨wordScope, lowScope, upperScope⟩ := e.fetchScope off site
  exact fetch_from_initial_frame c.platform f _ _ _ wordScope lowScope upperScope
    (e.image off site) e.misa pc (e.alignedCode off site)

private theorem Fetched.append {base : Address} {s t u : RAMMachine} {a b : List TraceEvent}
    (left : Fetched base s a t) (right : Fetched base t b u) : Fetched base s (a ++ b) u := by
  induction left with
  | done => exact right
  | next observation retire _ tail => exact .next observation retire (tail right)

private theorem patchWordEq (s : RAMMachine) (p v : Address) :
    patchWord s p v = patch s p (n := 8) v := by
  unfold patchWord patch
  congr 1

private theorem storeWordGrant {c : Context} {family : Family} {s : RAMMachine} {a p : Address}
    (e : Entry c family) (fr : ProtectedFrame c.footprint c.entry s)
    (g : WriteGrant s a p 8) : OrdinaryWordWrite s a p := by
  refine ⟨g.translated, g.permitted, ?_, g.unmasked, ?_, ?_, ?_⟩
  · intro word
    rw [patchWordEq]
    exact g.written word
  · obtain ⟨bits, status, mp⟩ := e.mstatus
    exact ⟨bits, (fr.1 .mstatus (by simp [ScratchRegister])).symm.trans status, mp⟩
  · exact (fr.1 .cur_privilege (by simp [ScratchRegister])).symm.trans e.privilege
  · obtain ⟨mode, selected⟩ := e.mode
    exact ⟨mode, c.platform.userMode c.entry s mode fr.1 selected⟩

private abbrev r : BitVec 5 → regidx := .Regidx

private theorem storeZero {c : Context} {family : Family} {s : RAMMachine}
    (e : Entry c family) (fr : ProtectedFrame c.footprint c.entry s)
    (ptr : s.regs.get? .x11 = some c.buffers.output) (off : BitVec 12)
    (grant : WriteGrant s (c.buffers.output + off.signExtend 64) p 8)
    (align : (c.buffers.output + off.signExtend 64).toNat % 8 = 0) :
    (execute_STORE off (r 0) (r 11) 8).run s = .ok (.Retire_Success ()) (patch s p (n := 8) (0#64)) := by
  have rp : (rX_bits (r 11)).run s = .ok c.buffers.output s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 _ ptr]
  have rz : (rX_bits (r 0)).run s = .ok (0#64) s := rfl
  have writes := virtualWordWrite (storeWordGrant e fr grant) align (0#64)
  rw [patchWordEq] at writes
  have unm := grant.unmasked
  have access :
      (vmem_write (r 11) (off.signExtend 64) 8 (0#64) (.Store .Data) false false false).run s =
      .ok (.Ok true) (patch s p (n := 8) (0#64)) := by
    change (rX_bits (.Regidx 11#5)).run s = .ok c.buffers.output s at rp
    simp only [EStateM.run] at rp unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, rp, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_STORE, run_bind, run_pure, width, rz]
  erw [show (Sail.BitVec.extractLsb (0#64) 63 0).setWidth 64 = (0#64) from rfl, access]
  rfl


theorem atSite_advance (base : Address) (off w : Nat) :
    atSite base off + BitVec.ofNat 64 w = atSite base (off+w) := by
  rw [atSite, atSite, BitVec.ofNat_add, BitVec.add_assoc]

private theorem offsetAt (base : Address) (off : Nat) (fit : off < 2^64) :
    (atSite base off - base).toNat = off := by
  unfold atSite
  rw [BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]

private theorem alignedOffset (p : Address) (i : Nat)
    (aligned : p.toNat % 8 = 0) (multiple : i % 8 = 0) :
    (p + BitVec.ofNat 64 i).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  simp [Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), aligned, multiple]

private theorem stageFrame (c : Context) (off : Nat) (s : RAMMachine)
    (f : ProtectedFrame c.footprint c.entry s) :
    ProtectedFrame c.footprint c.entry (put s .nextPC (atSite c.base (off + 4))) :=
  frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))

private theorem stepClear {c : Context} {family : Family} {s : RAMMachine} {off outputOff : Nat}
    (e : Entry c family) (f : ProtectedFrame c.footprint c.entry s)
    (pc : s.regs.get? .PC = some (atSite c.base off))
    (out : s.regs.get? .x11 = some c.buffers.output)
    (site : off ∈ offsets)
    (idx : (outputOff, 8) ∈ [(0,8),(8,8),(16,8),(24,8),(2,2),(0,2),(4,4)])
    (aligned : outputOff % 8 = 0) (bound : outputOff + 8 ≤ 32)
    (immEq : (BitVec.ofNat 12 outputOff).signExtend 64 = BitVec.ofNat 64 outputOff)
    (full : isRVC (halfword off) = false)
    (decoded : (encdec_backwards (BitVec.append (highHalf c.mapping c.base off) (halfword off))).run s =
      .ok (.STORE (BitVec.ofNat 12 outputOff, r 0, r 11, 8)) s)
    (observed : observeAt c.base s =
      some (atSite c.base off, none, some (c.buffers.output + BitVec.ofNat 64 outputOff, 8))) :
    let t := put (patch (put s .nextPC (atSite c.base (off + 4)))
      (c.physicalOutput + BitVec.ofNat 64 outputOff) (n := 8) (0#64)) .PC (atSite c.base (off + 4))
    Fetched c.base s [(atSite c.base off, none,
        some (c.buffers.output + BitVec.ofNat 64 outputOff, 8))] t ∧
      ProtectedFrame c.footprint c.entry t ∧
      t.regs.get? .PC = some (atSite c.base (off + 4)) ∧
      t.regs.get? .x11 = some c.buffers.output := by
  let u := put s .nextPC (atSite c.base (off + 4))
  let p := c.physicalOutput + BitVec.ofNat 64 outputOff
  let v := patch u p (n := 8) (0#64)
  let t := put v .PC (atSite c.base (off + 4))
  have fu : ProtectedFrame c.footprint c.entry u := stageFrame c off s f
  have fp : ProtectedFrame c.footprint u v := by
    apply patchFrame c.footprint u p 8 (0#64)
    intro i hi
    apply e.outputProtected
    refine ⟨outputOff + i, by omega, ?_⟩
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have ptr : u.regs.get? .x11 = some c.buffers.output := by
    exact (read_put_other s .nextPC .x11 _ (by decide)).trans out
  have ram : WriteGrant u (c.buffers.output + (BitVec.ofNat 12 outputOff).signExtend 64) p 8 := by
    rw [immEq]
    exact (e.stores u fu).1 outputOff 8 idx
  have perm : (c.buffers.output + (BitVec.ofNat 12 outputOff).signExtend 64).toNat % 8 = 0 := by
    rw [immEq]
    exact alignedOffset c.buffers.output outputOff e.buffers.outputExtent.1 aligned
  have effect : (executeSite (.STORE (BitVec.ofNat 12 outputOff, r 0, r 11, 8))).run u =
      .ok (.Retire_Success ()) v := storeZero e fu ptr _ ram perm
  have next : v.regs.get? .nextPC = some (atSite c.base (off + 4)) := by
    change (patch u p (n := 8) (0#64)).regs.get? .nextPC = _
    simp only [patch, List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons,
      List.foldl_nil, patchRAM]
    exact read_put s .nextPC _
  have fetched := fetchAt e f site pc
  simp only [full, Bool.false_eq_true, if_false] at fetched
  have written : (retireFetched executeSite).run s = .ok true t := by
    apply retire_base executeSite _ _ _ _ pc fetched decoded _ next
    simpa only [u, atSite_advance] using effect
  refine ⟨.next observed written (.done t), frame_trans (frame_trans fu fp) (frame_put _ _ _ _
    (by simp [ScratchRegister])), read_put v .PC _, ?_⟩
  rw [read_put_other v .PC .x11 _ (by decide)]
  change (patch u p (n := 8) (0#64)).regs.get? .x11 = _
  simp only [patch, List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons,
    List.foldl_nil, patchRAM]
  exact ptr


private def clearState (c : Context) (s : RAMMachine) (off dst : Nat) : RAMMachine :=
  let next := atSite c.base (off + 4)
  put (patch (put s .nextPC next) (c.physicalOutput + BitVec.ofNat 64 dst)
    (n := 8) (0#64)) .PC next

private def clearEvent (c : Context) (off dst : Nat) : TraceEvent :=
  (atSite c.base off, none, some (c.buffers.output + BitVec.ofNat 64 dst, 8))

private theorem observeClear (c : Context) (s : RAMMachine) (off : Nat)
    (pc : s.regs.get? .PC = some (atSite c.base off))
    (ptr : s.regs.get? .x11 = some c.buffers.output)
    (site : off = 0 ∨ off = 4 ∨ off = 8 ∨ off = 12) :
    observeAt c.base s = some (clearEvent c off (2 * off)) := by
  unfold observeAt
  rw [pc]
  simp only [Bind.bind, Option.bind]
  have eq := offsetAt c.base off (by rcases site with rfl | rfl | rfl | rfl <;> decide)
  rw [eq]
  rcases site with rfl | rfl | rfl | rfl <;> rw [ptr] <;> rfl

private theorem noLanding {c : Context} {family : Family} {s : RAMMachine} (e : Entry c family)
    (f : ProtectedFrame c.footprint c.entry s) : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s :=
  landing_disabled_of_frame f e.misa e.supervisor e.machine e.privilege

private def cleared (c : Context) : RAMMachine :=
  let s0 := clearState c c.entry 0 0
  let s1 := clearState c s0 4 8
  let s2 := clearState c s1 8 16
  clearState c s2 12 24

/-- Fetches and executes the four dword stores clearing the output buffer. -/
theorem fetched_clear {c : Context} {family : Family} (e : Entry c family) :
    Fetched c.base c.entry [clearEvent c 0 0, clearEvent c 4 8, clearEvent c 8 16,
      clearEvent c 12 24] (cleared c) ∧
    ProtectedFrame c.footprint c.entry (cleared c) ∧
    (cleared c).regs.get? .PC = some (atSite c.base 16) ∧
    (cleared c).regs.get? .x11 = some c.buffers.output := by
  have fr := frame_refl c.footprint c.entry
  have pc : c.entry.regs.get? .PC = some (atSite c.base 0) := by
    simpa [atSite] using e.pc
  obtain ⟨t0, f0, p0, o0⟩ := stepClear e fr pc e.output (by decide) (outputOff := 0)
    (by decide) (by decide) (by decide) rfl rfl
    (by rw [show BitVec.append (highHalf c.mapping c.base 0) (halfword 0) = 0x0005b023#32 by
        rw [highHalf, if_pos (by decide : 0 + 4 ≤ bytes.length)]
        decide +kernel]
        exact decode0 c.entry (noLanding e fr)) (observeClear c c.entry 0 pc e.output (.inl rfl))
  obtain ⟨t1, f1, p1, o1⟩ := stepClear e f0 p0 o0 (by decide) (outputOff := 8)
    (by decide) (by decide) (by decide) rfl rfl
    (by rw [show BitVec.append (highHalf c.mapping c.base 4) (halfword 4) = 0x0005b423#32 by
        rw [highHalf, if_pos (by decide : 4 + 4 ≤ bytes.length)]
        decide +kernel]
        exact decode4 _ (noLanding e f0)) (observeClear c _ 4 p0 o0 (.inr (.inl rfl)))
  obtain ⟨t2, f2, p2, o2⟩ := stepClear e f1 p1 o1 (by decide) (outputOff := 16)
    (by decide) (by decide) (by decide) rfl rfl
    (by rw [show BitVec.append (highHalf c.mapping c.base 8) (halfword 8) = 0x0005b823#32 by
        rw [highHalf, if_pos (by decide : 8 + 4 ≤ bytes.length)]
        decide +kernel]
        exact decode8 _ (noLanding e f1)) (observeClear c _ 8 p1 o1 (.inr (.inr (.inl rfl))))
  obtain ⟨t3, f3, p3, o3⟩ := stepClear e f2 p2 o2 (by decide) (outputOff := 24)
    (by decide) (by decide) (by decide) rfl rfl
    (by rw [show BitVec.append (highHalf c.mapping c.base 12) (halfword 12) = 0x0005bc23#32 by
        rw [highHalf, if_pos (by decide : 12 + 4 ≤ bytes.length)]
        decide +kernel]
        exact decode12 _ (noLanding e f2)) (observeClear c _ 12 p2 o2 (.inr (.inr (.inr rfl))))
  exact ⟨t0.append (t1.append (t2.append t3)), f3, p3, o3⟩

private inductive DecodedAt (c : Context) (s : RAMMachine) (off : Nat) : Nat → instruction → Prop
  | full (instr : instruction) (encoding : isRVC (halfword off) = false)
      (decode : (encdec_backwards (BitVec.append (highHalf c.mapping c.base off) (halfword off))).run s =
        .ok instr s) : DecodedAt c s off 4 instr
  | compressed (instr : instruction) (encoding : isRVC (halfword off) = true)
      (decode : (encdec_compressed_backwards (halfword off)).run s = .ok instr s) :
      DecodedAt c s off 2 instr

private theorem wordAt (m : LinuxMapping) (base : Address) (off : Nat) (valid : off + 4 ≤ bytes.length) :
    BitVec.append (highHalf m base off) (halfword off) = BitVec.append (halfword (off + 2)) (halfword off) := by
  rw [highHalf, if_pos valid]

private theorem retireAt {c : Context} {family : Family} {s t : RAMMachine}
    {off width : Nat} {instr : instruction} {next : Address}
    (e : Entry c family) (frame : ProtectedFrame c.footprint c.entry s)
    (pc : s.regs.get? .PC = some (atSite c.base off))
    (site : off ∈ offsets) (decoded : DecodedAt c s off width instr)
    (effect : (executeSite instr).run (put s .nextPC (atSite c.base (off + width))) =
      .ok (.Retire_Success ()) t)
    (target : t.regs.get? .nextPC = some next) :
    (retireFetched executeSite).run s = .ok true (put t .PC next) := by
  have fetch := fetchAt e frame site pc
  cases decoded with
  | full instr encoding decode =>
    simp only [encoding, Bool.false_eq_true, if_false] at fetch
    apply retire_base executeSite _ instr _ _ pc fetch decode _ target
    simpa only [atSite_advance] using effect
  | compressed instr encoding decode =>
    simp only [encoding, if_true] at fetch
    apply retire_compressed executeSite _ instr _ _ pc fetch decode _ target
    simpa only [atSite_advance] using effect

private def stage (c : Context) (s : RAMMachine) (off width : Nat) : RAMMachine :=
  put s .nextPC (atSite c.base (off + width))

private theorem frameStage {c : Context} {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.entry s) (off width : Nat) :
    ProtectedFrame c.footprint c.entry (stage c s off width) :=
  frame_trans frame (frame_put _ _ _ _ (by simp [ScratchRegister]))

private def registerStep (c : Context) (s : RAMMachine) (off width : Nat)
    (reg : Register) (value : RegisterType reg) : RAMMachine :=
  put (put (stage c s off width) reg value) .PC (atSite c.base (off + width))

private theorem registerTrace {c : Context} {family : Family} {s : RAMMachine}
    {off width : Nat} {instr : instruction} {reg : Register} {value : RegisterType reg}
    {ev : TraceEvent}
    (e : Entry c family) (frame : ProtectedFrame c.footprint c.entry s)
    (pc : s.regs.get? .PC = some (atSite c.base off)) (site : off ∈ offsets)
    (decoded : DecodedAt c s off width instr) (scratch : ScratchRegister reg)
    (nonPC : .nextPC ≠ reg)
    (effect : (executeSite instr).run (stage c s off width) =
      .ok (.Retire_Success ()) (put (stage c s off width) reg value))
    (observation : observeAt c.base s = some ev) :
    Fetched c.base s [ev] (registerStep c s off width reg value) ∧
    ProtectedFrame c.footprint c.entry (registerStep c s off width reg value) ∧
    (registerStep c s off width reg value).regs.get? .PC = some (atSite c.base (off + width)) := by
  have next := (read_put_other (stage c s off width) reg .nextPC value nonPC).trans
    (read_put s .nextPC (atSite c.base (off + width)))
  have retired := retireAt e frame pc site decoded effect next
  refine ⟨.next observation retired (.done _), ?_, read_put _ .PC _⟩
  exact frame_trans (frame_trans (frameStage frame off width) (frame_put _ _ _ _ scratch))
    (frame_put _ _ _ _ (by simp [ScratchRegister]))

private def pureEvent (c : Context) (pc : Nat) : TraceEvent := (atSite c.base pc, none, none)

private def loadEvent (c : Context) (pc off n : Nat) : TraceEvent :=
  (atSite c.base pc, some (c.buffers.input + BitVec.ofNat 64 off, n), none)

private def storeEvent (c : Context) (pc : Nat) (dst : Address) (n : Nat) : TraceEvent :=
  (atSite c.base pc, none, some (dst, n))

private theorem inputGrant {c : Context} {family : Family} {s : RAMMachine}
    (e : Entry c family) (f : ProtectedFrame c.footprint c.entry s)
    (ptr : s.regs.get? .x10 = some c.buffers.input) (off n : Nat)
    (slot : (off, n) ∈ [(0,8),(8,8),(16,4),(16,8),(24,8)])
    (width : n = 4 ∨ n = 8) (bound : off % 8 = 0) :
    (vmem_read (r 10) (BitVec.ofNat 64 off) n (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.mapping (c.buffers.input+BitVec.ofNat 64 off) n)) s := by
  let a := c.buffers.input + BitVec.ofNat 64 off
  obtain ⟨scope, grant, transform⟩ := e.load off n slot
  have grant' := c.platform.transport c.entry s a n _ f.1 f.2 scope grant
  have transform' := c.platform.transformLoad c.entry s a f.1 transform
  obtain ⟨bits, status, mp⟩ := e.mstatus
  have status' := (f.1 .mstatus (by simp [ScratchRegister])).symm.trans status
  have user := (f.1 .cur_privilege (by simp [ScratchRegister])).symm.trans e.privilege
  obtain ⟨mode, selected⟩ := e.mode
  have mode' := c.platform.userMode c.entry s mode f.1 selected
  have aligned := alignedOffset c.buffers.input off e.buffers.inputExtent.1 bound
  obtain rfl | rfl := width
  · have aligned4 : a.toNat % 4 = 0 := by
      have ha : a.toNat % 8 = 0 := aligned
      omega
    exact registerWidth4Read (r 10) (read10 s _ ptr) transform' bits mode status' mp user mode' grant' aligned4
  · exact registerWordRead (r 10) (read10 s _ ptr) transform' bits mode status' mp user mode' grant' aligned


private theorem patchRegs (s : RAMMachine) (p : Address) (n : Nat)
    (value : BitVec (8 * n)) : (patch s p (n := n) value).regs = s.regs := by
  unfold patch
  generalize List.range n = indices
  induction indices generalizing s with
  | nil => rfl
  | cons i tail ih => exact ih _

private theorem clearedReg (c : Context) (reg : Register) (pc : reg ≠ .PC)
    (next : reg ≠ .nextPC) : (cleared c).regs.get? reg = c.entry.regs.get? reg := by
  simp only [cleared, clearState, read_put_other _ _ _ _ pc, patchRegs,
    read_put_other _ _ _ _ next]

private theorem registerStepReg (c : Context) (s : RAMMachine) (off width : Nat)
    (reg dst : Register) (value : RegisterType dst) (pc : reg ≠ .PC)
    (next : reg ≠ .nextPC) (other : reg ≠ dst) :
    (registerStep c s off width dst value).regs.get? reg = s.regs.get? reg := by
  rw [registerStep, read_put_other _ _ _ _ pc, read_put_other _ _ _ _ other,
    stage, read_put_other _ _ _ _ next]

private theorem registerStepValue (c : Context) (s : RAMMachine) (off width : Nat)
    (reg : Register) (value : RegisterType reg) (pc : reg ≠ .PC) :
    (registerStep c s off width reg value).regs.get? reg = some value := by
  rw [registerStep, read_put_other _ _ _ _ pc, read_put]


private theorem stageRead {c : Context} {s : RAMMachine} {off width : Nat} {reg : Register}
    {value : RegisterType reg} (h : s.regs.get? reg = some value) (nonPC : reg ≠ .nextPC) :
    (stage c s off width).regs.get? reg = some value := by
  rw [stage, read_put_other _ _ _ _ nonPC, h]

def portWord (c : Context) : Address := (portAt c.mapping.byteAt c.buffers.input).zeroExtend 64

def portSwapped (a : Address) : Address :=
  ((a >>> (8 : Nat)) &&& 255#64) ||| ((a &&& 255#64) <<< (8 : Nat))

private def portSteps (c : Context) : RAMMachine :=
  let p := portWord c
  let s := registerStep c (cleared c) 16 4 .x16 p
  let s := registerStep c s 20 4 .x13 (p >>> (8 : Nat))
  let s := registerStep c s 24 4 .x13 ((p >>> (8 : Nat)) &&& 255#64)
  let s := registerStep c s 28 4 .x14 (p &&& 255#64)
  let s := registerStep c s 32 2 .x14 ((p &&& 255#64) <<< (8 : Nat))
  registerStep c s 34 4 .x16 (portSwapped p)

private theorem fetchedPort {c : Context} {family : Family} (e : Entry c family) :
    Fetched c.base (cleared c) [loadEvent c 16 8 8, pureEvent c 20, pureEvent c 24,
      pureEvent c 28, pureEvent c 32, pureEvent c 34] (portSteps c) ∧
    ProtectedFrame c.footprint c.entry (portSteps c) ∧
    (portSteps c).regs.get? .PC = some (atSite c.base 38) := by
  obtain ⟨_, f16, p16, _⟩ := fetched_clear e
  have input : (cleared c).regs.get? .x10 = some c.buffers.input :=
    (clearedReg c .x10 (by decide) (by decide)).trans e.input
  have reading := inputGrant e (frameStage f16 16 4) (stageRead (off := 16) (width := 4) input (by decide)) 8 8
    (by decide) (by decide) (by decide)
  change (vmem_read (r 10) (8#64) 8 (.Load .Data) false false false).run
    (stage c (cleared c) 16 4) = .ok (.Ok (mappedBytes c.mapping (c.buffers.input + 8) 8)) _ at reading
  rw [e.port] at reading
  let v := portWord c
  obtain ⟨t16, f20, p20⟩ := registerTrace (instr := .LOAD (8, r 10, r 16, false, 8)) (off := 16) (width := 4)
    (reg := .x16) (value := v)
    e f16 p16 (by decide)
    (by
      refine .full _ (by decide) ?_
      rw [wordAt c.mapping c.base 16 (by decide), show BitVec.append (halfword (16 + 2)) (halfword 16) = 0x00853803#32 from by decide]
      exact decode16 _ (noLanding e f16))
    (by simp [ScratchRegister]) (by decide)
    (by exact executeLoad _ 8 (r 16) 8 false (by decide) v reading _ (by
      have ext : extend_value false v = v := by
        change v.signExtend 64 = v
        simp
      rw [ext]
      exact write16 _ v))
    (ev := loadEvent c 16 8 8) (by
      simp only [observeAt, p16, Bind.bind, Option.bind, offsetAt c.base 16 (by decide)]
      rw [input]
      rfl)
  have hv16 := registerStepValue c (cleared c) 16 4 .x16 v (by decide)
  obtain ⟨t20, f24, p24⟩ := registerTrace (instr := .SHIFTIOP (8, r 16, r 13, .SRLI)) (off := 20) (width := 4)
    (reg := .x13) (value := (v >>> (8 : Nat)))
    e f20 p20 (by decide)
    (by
      refine .full _ (by decide) ?_
      rw [wordAt c.mapping c.base 20 (by decide), show BitVec.append (halfword (20 + 2)) (halfword 20) = 0x00885693#32 from by decide]
      exact decode20 _ (noLanding e f20))
    (by simp [ScratchRegister]) (by decide)
    (by exact srli8 _ v (read16 _ v (stageRead hv16 (by decide))))
    (ev := pureEvent c 20) (by
      simp only [observeAt, p20, Bind.bind, Option.bind, offsetAt c.base 20 (by decide)]
      rfl)
  have hv20 := registerStepValue c (registerStep c (cleared c) 16 4 .x16 v) 20 4 .x13 (v >>> (8 : Nat)) (by decide)
  obtain ⟨t24, f28, p28⟩ := registerTrace (instr := .ITYPE (255, r 13, r 13, .ANDI)) (off := 24) (width := 4)
    (reg := .x13) (value := ((v >>> (8 : Nat)) &&& 255#64))
    e f24 p24 (by decide)
    (by
      refine .full _ (by decide) ?_
      rw [wordAt c.mapping c.base 24 (by decide), show BitVec.append (halfword (24 + 2)) (halfword 24) = 0x0ff6f693#32 from by decide]
      exact decode24 _ (noLanding e f24))
    (by simp [ScratchRegister]) (by decide)
    (by exact mask13 _ _ (read13 _ _ (stageRead hv20 (by decide))))
    (ev := pureEvent c 24) (by
      simp only [observeAt, p24, Bind.bind, Option.bind, offsetAt c.base 24 (by decide)]
      rfl)
  have hv24 := registerStepValue c (registerStep c (registerStep c (cleared c) 16 4 .x16 v) 20 4 .x13 (v >>> (8 : Nat))) 24 4 .x13 ((v >>> (8 : Nat)) &&& 255#64) (by decide)
  obtain ⟨t28, f32, p32⟩ := registerTrace (instr := .ITYPE (255, r 16, r 14, .ANDI)) (off := 28) (width := 4)
    (reg := .x14) (value := (v &&& 255#64))
    e f28 p28 (by decide)
    (by
      refine .full _ (by decide) ?_
      rw [wordAt c.mapping c.base 28 (by decide), show BitVec.append (halfword (28 + 2)) (halfword 28) = 0x0ff87713#32 from by decide]
      exact decode28 _ (noLanding e f28))
    (by simp [ScratchRegister]) (by decide)
    (by refine ?_; exact mask16 _ v (read16 _ v (stageRead (
      (registerStepReg _ _ _ _ .x16 .x13 _ (by decide) (by decide) (by decide)).trans ((registerStepReg _ _ _ _ .x16 .x13 _ (by decide) (by decide) (by decide)).trans hv16)) (by decide))))
    (ev := pureEvent c 28) (by
      simp only [observeAt, p28, Bind.bind, Option.bind, offsetAt c.base 28 (by decide)]
      rfl)
  have hv28 := registerStepValue c (registerStep c (registerStep c (registerStep c (cleared c) 16 4 .x16 v) 20 4 .x13 (v >>> (8 : Nat))) 24 4 .x13 ((v >>> (8 : Nat)) &&& 255#64)) 28 4 .x14 (v &&& 255#64) (by decide)
  obtain ⟨t32, f34, p34⟩ := registerTrace (instr := .C_SLLI (8, r 14)) (off := 32) (width := 2)
    (reg := .x14) (value := ((v &&& 255#64) <<< (8 : Nat)))
    e f32 p32 (by decide)
    (.compressed _ (by decide) (decode32 _ (zca_of_frame f32 e.misa)))
    (by simp [ScratchRegister]) (by decide)
    (by exact slli8 _ _ (read14 _ _ (stageRead hv28 (by decide))))
    (ev := pureEvent c 32) (by
      simp only [observeAt, p32, Bind.bind, Option.bind, offsetAt c.base 32 (by decide)]
      rfl)
  have hv32 := registerStepValue c (registerStep c (registerStep c (registerStep c (registerStep c (cleared c) 16 4 .x16 v) 20 4 .x13 (v >>> (8 : Nat))) 24 4 .x13 ((v >>> (8 : Nat)) &&& 255#64)) 28 4 .x14 (v &&& 255#64)) 32 2 .x14 ((v &&& 255#64) <<< (8 : Nat)) (by decide)
  obtain ⟨t34, f38, p38⟩ := registerTrace (instr := .RTYPE (r 14, r 13, r 16, .OR)) (off := 34) (width := 4)
    (reg := .x16) (value := (portSwapped v))
    e f34 p34 (by decide)
    (by
      refine .full _ (by decide) ?_
      rw [wordAt c.mapping c.base 34 (by decide), show BitVec.append (halfword (34 + 2)) (halfword 34) = 0x00e6e833#32 from by decide]
      exact decode34 _ (noLanding e f34))
    (by simp [ScratchRegister]) (by decide)
    (by exact mergePort _ _ _ (read13 _ _ (stageRead (
      (registerStepReg _ _ _ _ .x13 .x14 _ (by decide) (by decide) (by decide)).trans ((registerStepReg _ _ _ _ .x13 .x14 _ (by decide) (by decide) (by decide)).trans hv24)) (by decide))) (read14 _ _ (stageRead hv32 (by decide))))
    (ev := pureEvent c 34) (by
      simp only [observeAt, p34, Bind.bind, Option.bind, offsetAt c.base 34 (by decide)]
      rfl)
  exact ⟨t16.append (t20.append (t24.append (t28.append (t32.append t34)))), f38, p38⟩

private def storeStep (c : Context) (s : RAMMachine) (off width : Nat)
    (p : Address) (n : Nat) (value : Address) : RAMMachine :=
  put (patch (stage c s off width) p (n := n) (value.extractLsb' 0 (8 * n)))
    .PC (atSite c.base (off + width))

private theorem storeStepReg (c : Context) (s : RAMMachine) (off width : Nat)
    (p : Address) (n : Nat) (value : Address) (reg : Register) (pc : reg ≠ .PC)
    (next : reg ≠ .nextPC) :
    (storeStep c s off width p n value).regs.get? reg = s.regs.get? reg := by
  rw [storeStep, read_put_other _ _ _ _ pc, patchRegs, stage, read_put_other _ _ _ _ next]

private theorem storeTrace {c : Context} {family : Family} {s : RAMMachine}
    {off width n : Nat} {instr : instruction} {p value : Address} {ev : TraceEvent}
    (e : Entry c family) (frame : ProtectedFrame c.footprint c.entry s)
    (pc : s.regs.get? .PC = some (atSite c.base off)) (site : off ∈ offsets)
    (decoded : DecodedAt c s off width instr)
    (safe : ∀ i < n, ¬ c.footprint (p + BitVec.ofNat 64 i).toNat)
    (effect : (executeSite instr).run (stage c s off width) = .ok (.Retire_Success ())
      (patch (stage c s off width) p (n := n) (value.extractLsb' 0 (8 * n))))
    (observation : observeAt c.base s = some ev) :
    Fetched c.base s [ev] (storeStep c s off width p n value) ∧
    ProtectedFrame c.footprint c.entry (storeStep c s off width p n value) ∧
    (storeStep c s off width p n value).regs.get? .PC = some (atSite c.base (off + width)) := by
  have next : (patch (stage c s off width) p (n := n)
        (value.extractLsb' 0 (8 * n))).regs.get? .nextPC = some (atSite c.base (off + width)) := by
    rw [patchRegs]
    exact read_put s .nextPC _
  have retired := retireAt e frame pc site decoded effect next
  refine ⟨.next observation retired (.done _), ?_, read_put _ .PC _⟩
  exact frame_trans (frame_trans (frameStage frame off width)
    (patchFrame _ _ _ _ _ safe)) (frame_put _ _ _ _ (by simp [ScratchRegister]))

private theorem inputEffect {c : Context} {family : Family} {s t : RAMMachine}
    (e : Entry c family) (f : ProtectedFrame c.footprint c.entry s)
    (input : s.regs.get? .x10 = some c.buffers.input) (imm : BitVec 12)
    (offset n : Nat) (address : imm.signExtend 64 = BitVec.ofNat 64 offset)
    (slot : (offset, n) ∈ [(0,8),(8,8),(16,4),(16,8),(24,8)])
    (width : n = 4 ∨ n = 8) (aligned : offset % 8 = 0)
    (dst : regidx) (unsigned : Bool)
    (write : (wX_bits dst (extend_value unsigned
      (mappedBytes c.mapping (c.buffers.input + BitVec.ofNat 64 offset) n))).run s = .ok () t) :
    (execute_LOAD imm (r 10) dst unsigned n).run s = .ok (.Retire_Success ()) t := by
  have supported : (n ≤b LeanRV64D.Functions.xlen_bytes) = true := by
    rcases width with rfl | rfl <;> decide
  apply executeLoad s imm dst n unsigned supported _ _ t write
  rw [address]
  exact inputGrant e f input offset n slot width aligned

private theorem ordinaryStore {c : Context} {family : Family} {s : RAMMachine} {n : Nat}
    (e : Entry c family) (f : ProtectedFrame c.footprint c.entry s)
    (ptr src : regidx) (base offset physical value : Address) (imm : BitVec 12)
    (addr : imm.signExtend 64 = offset)
    (baseReg : (rX_bits ptr).run s = .ok base s) (dataReg : (rX_bits src).run s = .ok value s)
    (grant : WriteGrant s (base + offset) physical n)
    (width : n = 2 ∨ n = 4 ∨ n = 8) (aligned : (base + offset).toNat % n = 0) :
    (execute_STORE imm src ptr n).run s = .ok (.Retire_Success ())
      (patch s physical (n := n) (value.extractLsb' 0 (8 * n))) := by
  have supported : (n ≤b LeanRV64D.Functions.xlen_bytes) = true := by
    rcases width with rfl | rfl | rfl <;> decide
  apply executeStore imm n value width supported dataReg
  rw [addr]
  apply registerWrite _ baseReg grant
  obtain ⟨m, oldStatus, mp⟩ := e.mstatus
  have status := (f.1 .mstatus (by simp [ScratchRegister])).symm.trans oldStatus
  have user := (f.1 .cur_privilege (by simp [ScratchRegister])).symm.trans e.privilege
  obtain ⟨mode, selected⟩ := e.mode
  have mode' := c.platform.userMode c.entry s mode f.1 selected
  rcases width with rfl | rfl | rfl
  · exact virtualWrite2 grant aligned m mode status mp user mode' _
  · exact virtualWrite4 grant aligned m mode status mp user mode' _
  · exact virtualWrite8 grant aligned m mode status mp user mode' _

private theorem alignedWithin (ptr : Address) (offset n : Nat)
    (aligned : ptr.toNat % 8 = 0) (width : n ∣ 8) (multiple : offset % n = 0) :
    (ptr + BitVec.ofNat 64 offset).toNat % n = 0 := by
  have h : n ∣ 2^64 := Nat.dvd_trans width (by decide : 8 ∣ 2^64)
  have base : ptr.toNat % n = 0 := by rw [← Nat.mod_mod_of_dvd _ width, aligned, Nat.zero_mod]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ h, Nat.add_mod,
    Nat.mod_mod_of_dvd _ h, base, multiple, Nat.add_zero, Nat.zero_mod]

private theorem safeOutput {c : Context} {family : Family} (e : Entry c family)
    (off n : Nat) (bound : off + n ≤ 32) (i : Nat) (hi : i < n) :
    ¬ c.footprint ((c.physicalOutput + BitVec.ofNat 64 off) + BitVec.ofNat 64 i).toNat := by
  apply e.outputProtected
  exact ⟨off + i, by omega, (atSite_advance c.physicalOutput off i)⟩

private def portStored (c : Context) : RAMMachine :=
  storeStep c (portSteps c) 38 4 (c.physicalOutput + 2) 2 (portSwapped (portWord c))

private theorem portStepReg (c : Context) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC)
    (r13 : reg ≠ .x13) (r14 : reg ≠ .x14) (r16 : reg ≠ .x16) :
    (portSteps c).regs.get? reg = c.entry.regs.get? reg := by
  simp only [portSteps, registerStepReg _ _ _ _ _ _ _ pc next r13,
    registerStepReg _ _ _ _ _ _ _ pc next r14, registerStepReg _ _ _ _ _ _ _ pc next r16,
    clearedReg _ _ pc next]

private theorem portStoredReg (c : Context) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC)
    (r13 : reg ≠ .x13) (r14 : reg ≠ .x14) (r16 : reg ≠ .x16) :
    (portStored c).regs.get? reg = c.entry.regs.get? reg := by
  rw [portStored, storeStepReg _ _ _ _ _ _ _ _ pc next, portStepReg _ _ pc next r13 r14 r16]

private theorem fetchedPortStore {c : Context} {family : Family} (e : Entry c family) :
    Fetched c.base (portSteps c) [storeEvent c 38 (c.buffers.output + 2) 2] (portStored c) ∧
    ProtectedFrame c.footprint c.entry (portStored c) ∧
    (portStored c).regs.get? .PC = some (atSite c.base 42) := by
  obtain ⟨_, frame, pc⟩ := fetchedPort e
  have dst := (portStepReg c .x11 (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans e.output
  have data : (portSteps c).regs.get? .x16 = some (portSwapped (portWord c)) := by
    unfold portSteps
    apply registerStepValue
    decide
  have sf := frameStage frame 38 4
  have grant := (e.stores _ sf).1 2 2 (by decide)
  apply storeTrace (instr := .STORE (2, r 16, r 11, 2)) e frame pc (by decide)
  · refine .full _ (by decide) ?_
    rw [wordAt c.mapping c.base 38 (by decide),
      show BitVec.append (halfword 40) (halfword 38) = 0x01059123#32 by decide]
    exact decode38 _ (noLanding e frame)
  · exact safeOutput e 2 2 (by decide)
  · exact ordinaryStore e sf (r 11) (r 16) c.buffers.output 2 _ _ 2 rfl
      (read11 _ _ (stageRead dst (by decide))) (read16 _ _ (stageRead data (by decide)))
      grant (by decide) (alignedWithin _ 2 2 e.buffers.outputExtent.1 (by decide) (by decide))
  · simp only [observeAt, pc, Bind.bind, Option.bind, offsetAt c.base 38 (by decide)]
    rw [dst]
    rfl

private def familyLoaded (c : Context) (f : Family) : RAMMachine :=
  registerStep c (portStored c) 42 2 .x13 (BitVec.ofNat 64 f.portableCode)

private def familyReady (c : Context) (f : Family) : RAMMachine :=
  registerStep c (familyLoaded c f) 44 2 .x14 6

private def branchDst : Family → Nat
  | .ipv4 => 50
  | .ipv6 => 70

private def branchNext (c : Context) (s : RAMMachine) : Family → RAMMachine
  | .ipv4 => s
  | .ipv6 => put s .nextPC (atSite c.base 70)

private def branchStep (c : Context) (s : RAMMachine) (family : Family) : RAMMachine :=
  put (branchNext c (stage c s 46 4) family) .PC (atSite c.base (branchDst family))

private theorem branchStepReg (c : Context) (s : RAMMachine) (family : Family)
    (reg : Register) (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (branchStep c s family).regs.get? reg = s.regs.get? reg := by
  cases family <;> simp only [branchStep, branchNext, stage, read_put_other _ _ _ _ pc,
    read_put_other _ _ _ _ next]

private theorem branchEffect {c : Context} {family : Family} {s : RAMMachine}
    (e : Entry c family) (f : ProtectedFrame c.footprint c.entry s)
    (pc : s.regs.get? .PC = some (atSite c.base 46))
    (a : (rX_bits (r 14)).run s = .ok (6#64) s)
    (b : (rX_bits (r 13)).run s = .ok (BitVec.ofNat 64 family.portableCode) s) :
    (execute_BTYPE 24 (r 14) (r 13) .BEQ).run s =
      .ok (.Retire_Success ()) (branchNext c s family) := by
  cases family with
  | ipv4 =>
    have ne : (BitVec.ofNat 64 Family.ipv4.portableCode == 6#64) = false := by decide
    simp only [execute_BTYPE, run_bind, a, b, ne, Bool.false_eq_true, if_false, run_pure]
    rfl
  | ipv6 =>
    have eq : (BitVec.ofNat 64 Family.ipv6.portableCode == 6#64) = true := by decide
    have step : atSite c.base 46 + sign_extend (m := 64) (24#13) = atSite c.base 70 :=
      atSite_advance c.base 46 24
    simp only [execute_BTYPE, run_bind, run_pure, a, b, eq, if_true, run_read s .PC _ pc]
    change (jump_to (atSite c.base 46 + sign_extend (m := 64) (24#13))).run s = _
    rw [step]
    exact permit_jump s _ (e.alignedCode 70 (by decide)) (zca_of_frame f e.misa)

private theorem fetchedFamily {c : Context} {family : Family} (e : Entry c family) :
    Fetched c.base (portStored c) [loadEvent c 42 0 8, pureEvent c 44, pureEvent c 46]
      (branchStep c (familyReady c family) family) ∧
    ProtectedFrame c.footprint c.entry (branchStep c (familyReady c family) family) ∧
    (branchStep c (familyReady c family) family).regs.get? .PC =
      some (atSite c.base (branchDst family)) := by
  obtain ⟨_, f42, p42⟩ := fetchedPortStore e
  have input := (portStoredReg c .x10 (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans e.input
  obtain ⟨t42, f44, p44⟩ := registerTrace (off := 42) (width := 2)
    (instr := .C_LD (0, .Cregidx 2, .Cregidx 5))
    (reg := .x13) (value := BitVec.ofNat 64 family.portableCode)
    e f42 p42 (by decide) (.compressed _ (by decide) (decode42 _ (zca_of_frame f42 e.misa)))
    (by simp [ScratchRegister]) (by decide)
    (by
      apply inputEffect e (frameStage f42 42 2) (stageRead input (by decide)) 0 0 8
        rfl (by decide) (.inr rfl) (by decide) (r 13) false
      rw [show c.buffers.input + BitVec.ofNat 64 0 = c.buffers.input by simp, e.family]
      have same (v : Address) : extend_value false v = v := by
        change v.signExtend 64 = v
        simp
      rw [same]
      exact write13 _ _)
    (ev := loadEvent c 42 0 8) (by
      simp only [observeAt, p42, Bind.bind, Option.bind, offsetAt c.base 42 (by decide)]
      rw [input]
      rfl)
  obtain ⟨t44, f46, p46⟩ := registerTrace (off := 44) (width := 2)
    (instr := .C_LI (6, r 14)) (reg := .x14) (value := 6#64)
    e f44 p44 (by decide) (.compressed _ (by decide) (decode44 _ (zca_of_frame f44 e.misa)))
    (by simp [ScratchRegister]) (by decide) (li14 _ 6)
    (ev := pureEvent c 44) (by
      simp only [observeAt, p44, Bind.bind, Option.bind, offsetAt c.base 44 (by decide)]
      rfl)
  have decoded : DecodedAt c (familyReady c family) 46 4 (.BTYPE (24, r 14, r 13, .BEQ)) := by
    refine .full _ (by decide) ?_
    rw [wordAt c.mapping c.base 46 (by decide),
      show BitVec.append (halfword 48) (halfword 46) = 0x00e68c63#32 by decide]
    exact decode46 _ (noLanding e f46)
  let s := familyReady c family
  let u := stage c s 46 4
  have sf := frameStage f46 46 4
  have a : u.regs.get? .x14 = some 6#64 := stageRead
    (registerStepValue c (familyLoaded c family) 44 2 .x14 6 (by decide)) (by decide)
  have b : u.regs.get? .x13 = some (BitVec.ofNat 64 family.portableCode) := stageRead
    ((registerStepReg c _ 44 2 .x13 .x14 6 (by decide) (by decide) (by decide)).trans
      (registerStepValue c (portStored c) 42 2 .x13 _ (by decide))) (by decide)
  have upc : u.regs.get? .PC = some (atSite c.base 46) := stageRead p46 (by decide)
  have effect := branchEffect e sf upc (read14 u _ a) (read13 u _ b)
  have next : (branchNext c u family).regs.get? .nextPC = some (atSite c.base (branchDst family)) := by
    cases family
    · exact read_put s .nextPC _
    · exact read_put u .nextPC _
  have retired := retireAt e f46 p46 (by decide) decoded effect next
  have observed : observeAt c.base s = some (pureEvent c 46) := by
    change observeAt c.base (familyReady c family) = _
    unfold observeAt
    rw [show (familyReady c family).regs.get? .PC = some (atSite c.base 46) from p46]
    simp only [Bind.bind, Option.bind, offsetAt c.base 46 (by decide)]
    rfl
  refine ⟨t42.append (t44.append (.next observed retired (.done _))), ?_, read_put _ .PC _⟩
  have fnext : ProtectedFrame c.footprint c.entry (branchNext c u family) := by
    cases family
    · exact sf
    · exact frame_trans sf (frame_put _ _ _ _ (by simp [ScratchRegister]))
  exact frame_trans fnext (frame_put _ _ _ _ (by simp [ScratchRegister]))

private theorem loadTrace {c : Context} {family : Family} {s : RAMMachine}
    {off w n inputOff : Nat} {instr : instruction} {dst : Register} {dstReg : regidx}
    {unsigned : Bool} {imm : BitVec 12}
    (e : Entry c family) (frame : ProtectedFrame c.footprint c.entry s)
    (pc : s.regs.get? .PC = some (atSite c.base off))
    (input : s.regs.get? .x10 = some c.buffers.input)
    (site : off ∈ offsets) (decoded : DecodedAt c s off w instr)
    (slot : (inputOff, n) ∈ [(0,8),(8,8),(16,4),(16,8),(24,8)])
    (size : n = 4 ∨ n = 8) (aligned : inputOff % 8 = 0)
    (immEq : imm.signExtend 64 = BitVec.ofNat 64 inputOff)
    (exec : executeSite instr = execute_LOAD imm (r 10) dstReg unsigned n)
    (scratch : ScratchRegister dst) (nonPC : .nextPC ≠ dst)
    (kind : Address = RegisterType dst)
    (write : ∀ (value : Address) t, (wX_bits dstReg value).run t = .ok () (put t dst (cast kind value)))
    (observed : observeAt c.base s = some (loadEvent c off inputOff n)) :
    let value := cast kind (extend_value unsigned (mappedBytes c.mapping
      (c.buffers.input + BitVec.ofNat 64 inputOff) n))
    Fetched c.base s [loadEvent c off inputOff n] (registerStep c s off w dst value) ∧
    ProtectedFrame c.footprint c.entry (registerStep c s off w dst value) ∧
      (registerStep c s off w dst value).regs.get? .PC = some (atSite c.base (off + w)) := by
  apply registerTrace e frame pc site decoded scratch nonPC _ observed
  rw [exec]
  exact inputEffect e (frameStage frame off w) (stageRead input (by decide)) imm inputOff n immEq
    slot size aligned dstReg unsigned (write _ _)

private theorem outputTrace {c : Context} {family : Family} {s : RAMMachine}
    {off w n outputOff : Nat} {instr : instruction} {src : regidx} {value : Address} {imm : BitVec 12}
    (e : Entry c family) (frame : ProtectedFrame c.footprint c.entry s)
    (pc : s.regs.get? .PC = some (atSite c.base off))
    (output : s.regs.get? .x11 = some c.buffers.output)
    (site : off ∈ offsets) (decoded : DecodedAt c s off w instr)
    (slot : (outputOff, n) ∈ [(0,8),(8,8),(16,8),(24,8),(2,2),(0,2),(4,4)])
    (bound : outputOff + n ≤ 32)
    (size : n = 2 ∨ n = 4 ∨ n = 8) (divides : n ∣ 8) (aligned : outputOff % n = 0)
    (immEq : imm.signExtend 64 = BitVec.ofNat 64 outputOff)
    (exec : executeSite instr = execute_STORE imm src (r 11) n)
    (read : (rX_bits src).run (stage c s off w) = .ok value (stage c s off w))
    (observed : observeAt c.base s =
      some (storeEvent c off (c.buffers.output + BitVec.ofNat 64 outputOff) n)) :
    let t := storeStep c s off w (c.physicalOutput + BitVec.ofNat 64 outputOff) n value
    Fetched c.base s [storeEvent c off (c.buffers.output + BitVec.ofNat 64 outputOff) n] t ∧
    ProtectedFrame c.footprint c.entry t ∧ t.regs.get? .PC = some (atSite c.base (off + w)) := by
  have sf := frameStage frame off w
  apply storeTrace e frame pc site decoded (safeOutput e outputOff n bound) _ observed
  rw [exec]
  exact ordinaryStore e sf (r 11) src c.buffers.output (BitVec.ofNat 64 outputOff) _ value imm immEq
    (read11 _ _ (stageRead output (by decide))) read ((e.stores _ sf).1 outputOff n slot) size
    (alignedWithin _ outputOff n e.buffers.outputExtent.1 divides aligned)

private theorem lengthTrace {c : Context} {family : Family} {s : RAMMachine}
    {off : Nat} {value : Address}
    (e : Entry c family) (frame : ProtectedFrame c.footprint c.entry s)
    (pc : s.regs.get? .PC = some (atSite c.base off))
    (length : s.regs.get? .x12 = some c.buffers.length)
    (data : s.regs.get? .x14 = some value)
    (site : off ∈ offsets) (same : halfword off = 0xe218#16)
    (observed : observeAt c.base s = some (storeEvent c off c.buffers.length 8)) :
    let t := storeStep c s off 2 c.physicalLength 8 value
    Fetched c.base s [storeEvent c off c.buffers.length 8] t ∧
    ProtectedFrame c.footprint c.entry t ∧ t.regs.get? .PC = some (atSite c.base (off + 2)) := by
  have sf := frameStage frame off 2
  apply storeTrace (instr := .C_SD (0, .Cregidx 4, .Cregidx 6)) e frame pc site
  · refine .compressed _ (by rw [same]; decide) ?_
    rw [same]
    exact decode64 _ (zca_of_frame frame e.misa)
  · intro i hi
    exact e.lengthProtected _ ⟨i, hi, rfl⟩
  · have g : WriteGrant (stage c s off 2) (c.buffers.length + 0#64) c.physicalLength 8 := by
      simpa only [BitVec.add_zero] using (e.stores _ sf).2
    exact ordinaryStore e sf (r 12) (r 14) c.buffers.length (0#64) _ _ 0 rfl
      (read12 _ _ (stageRead length (by decide))) (read14 _ _ (stageRead data (by decide)))
      g (by decide) (by rw [BitVec.add_zero]; exact e.buffers.lengthExtent.1)
  · exact observed

private def returned (c : Context) (s : RAMMachine) (off : Nat) : RAMMachine :=
  put (put (stage c s off 2) .nextPC c.target) .PC c.target

private theorem returnedReg (c : Context) (s : RAMMachine) (off : Nat) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (returned c s off).regs.get? reg = s.regs.get? reg := by
  simp only [returned, stage, read_put_other _ _ _ _ pc, read_put_other _ _ _ _ next]

private theorem returnTrace {c : Context} {family : Family} {s : RAMMachine} {off : Nat}
    (e : Entry c family) (frame : ProtectedFrame c.footprint c.entry s)
    (pc : s.regs.get? .PC = some (atSite c.base off))
    (ra : s.regs.get? .x1 = some c.target) (site : off ∈ offsets) (same : halfword off = 0x8082#16)
    (observed : observeAt c.base s = some (pureEvent c off)) :
    Fetched c.base s [pureEvent c off] (returned c s off) := by
  let u := stage c s off 2
  have decoded : DecodedAt c s off 2 (.C_JR (r 1)) := by
    refine .compressed _ (by rw [same]; decide) ?_
    rw [same]
    exact decode68 _ (zca_of_frame frame e.misa)
  have f := frameStage frame off 2
  have effect : (executeSite (.C_JR (r 1))).run u = .ok (.Retire_Success ()) (put u .nextPC c.target) :=
    return_to_link u _ _ (stageRead ra (by decide)) (read_put s .nextPC _) e.returnAligned
      (zca_of_frame f e.misa) (noLanding e f)
  exact .next observed (retireAt e frame pc site decoded effect (read_put u .nextPC _)) (.done _)

private theorem readyReg (c : Context) (family : Family) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC)
    (r13 : reg ≠ .x13) (r14 : reg ≠ .x14) (r16 : reg ≠ .x16) :
    (branchStep c (familyReady c family) family).regs.get? reg = c.entry.regs.get? reg := by
  simp only [branchStepReg _ _ _ _ pc next, familyReady, familyLoaded,
    registerStepReg _ _ _ _ _ _ _ pc next r13, registerStepReg _ _ _ _ _ _ _ pc next r14,
    portStoredReg _ _ pc next r13 r14 r16]

def ipWord (c : Context) (offset n : Nat) (unsigned : Bool) : Address :=
  extend_value unsigned (mappedBytes c.mapping (c.buffers.input + BitVec.ofNat 64 offset) n)

private theorem familyLiteral {c : Context} {family : Family} {s : RAMMachine}
    {off : Nat} {val : BitVec 6}
    (e : Entry c family) (frame : ProtectedFrame c.footprint c.entry s)
    (pc : s.regs.get? .PC = some (atSite c.base off)) (site : off ∈ offsets)
    (decoded : DecodedAt c s off 2 (.C_LI (val, r 14)))
    (observed : observeAt c.base s = some (pureEvent c off)) :
    let t := registerStep c s off 2 .x14 ((val.signExtend 12).signExtend 64)
    Fetched c.base s [pureEvent c off] t ∧
    ProtectedFrame c.footprint c.entry t ∧ t.regs.get? .PC = some (atSite c.base (off + 2)) :=
  registerTrace e frame pc site decoded (by simp [ScratchRegister]) (by decide) (li14 _ _) observed

private theorem statusTrace {c : Context} {family : Family} {s : RAMMachine} {off : Nat}
    (e : Entry c family) (frame : ProtectedFrame c.footprint c.entry s)
    (pc : s.regs.get? .PC = some (atSite c.base off)) (site : off ∈ offsets)
    (same : halfword off = 0x4501#16)
    (observed : observeAt c.base s = some (pureEvent c off)) :
    let t := registerStep c s off 2 .x10 0
    Fetched c.base s [pureEvent c off] t ∧
    ProtectedFrame c.footprint c.entry t ∧ t.regs.get? .PC = some (atSite c.base (off + 2)) := by
  apply registerTrace (instr := .C_LI (0, r 10)) e frame pc site _
    (by simp [ScratchRegister]) (by decide) (liZero _) observed
  refine .compressed _ (by rw [same]; decide) ?_
  rw [same]
  exact decode66 _ (zca_of_frame frame e.misa)

def finishipv4 (c : Context) : RAMMachine :=
  let s50 := branchStep c (familyReady c .ipv4) .ipv4
  let s52 := registerStep c s50 50 2 .x14 2#64
  let s56 := storeStep c s52 52 4 (c.physicalOutput + 0#64) 2 2#64
  let s60 := registerStep c s56 56 4 .x14 (ipWord c 16 4 true)
  let s62 := storeStep c s60 60 2 (c.physicalOutput + 4#64) 4 (ipWord c 16 4 true)
  let s64 := registerStep c s62 62 2 .x14 16#64
  let s66 := storeStep c s64 64 2 c.physicalLength 8 16#64
  let s68 := registerStep c s66 66 2 .x10 0
  let s70 := returned c s68 68
  s70

set_option linter.unusedSimpArgs false in
private theorem fetchedipv4 {c : Context} (e : Entry c .ipv4) :
    Fetched c.base (branchStep c (familyReady c .ipv4) .ipv4)
      [pureEvent c 50, storeEvent c 52 (c.buffers.output + 0#64) 2,
       loadEvent c 56 16 4, storeEvent c 60 (c.buffers.output + 4#64) 4,
       pureEvent c 62, storeEvent c 64 c.buffers.length 8,
       pureEvent c 66, pureEvent c 68] (finishipv4 c) := by
  let s50 := branchStep c (familyReady c .ipv4) .ipv4
  let s52 := registerStep c s50 50 2 .x14 2#64
  let s56 := storeStep c s52 52 4 (c.physicalOutput + 0#64) 2 2#64
  let s60 := registerStep c s56 56 4 .x14 (ipWord c 16 4 true)
  let s62 := storeStep c s60 60 2 (c.physicalOutput + 4#64) 4 (ipWord c 16 4 true)
  let s64 := registerStep c s62 62 2 .x14 16#64
  let s66 := storeStep c s64 64 2 c.physicalLength 8 16#64
  let s68 := registerStep c s66 66 2 .x10 0
  let s70 := returned c s68 68
  obtain ⟨_, f50, p50⟩ := fetchedFamily e
  change ProtectedFrame c.footprint c.entry s50 at f50
  change s50.regs.get? .PC = some (atSite c.base 50) at p50
  obtain ⟨t50, f52, p52⟩ := familyLiteral (val := 2) e f50 p50 (by decide)
    (.compressed _ (by decide) (decode50 _ (zca_of_frame f50 e.misa)))
    (by simp only [observeAt, p50, Bind.bind, Option.bind, offsetAt c.base 50 (by decide)]
        rfl)
  change ProtectedFrame c.footprint c.entry s52 at f52
  change s52.regs.get? .PC = some (atSite c.base 52) at p52
  have x1152 : s52.regs.get? .x11 = some c.buffers.output := by
    dsimp only [s50, s52]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg, readyReg, e.input, e.output, e.length, e.ra]
  have x1452 : s52.regs.get? .x14 = some 2#64 := by
    dsimp only [s50, s52]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg, readyReg, e.input, e.output, e.length, e.ra]
  obtain ⟨t52, f56, p56⟩ := outputTrace (instr := .STORE (0, r 14, r 11, 2)) (src := r 14)
    (imm := 0) (n := 2) (outputOff := 0) e f52 p52 x1152 (by decide)
    (by refine .full _ (by decide) ?_
        rw [wordAt c.mapping c.base 52 (by decide),
          show BitVec.append (halfword 54) (halfword 52) = 0x00e59023#32 by decide]
        exact decode52 _ (noLanding e f52))
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (read14 _ _ (stageRead x1452 (by decide)))
    (by simp only [observeAt, p52, Bind.bind, Option.bind, offsetAt c.base 52 (by decide)]
        rw [x1152]
        change _ = some (storeEvent c 52 (c.buffers.output + 0#64) 2)
        rw [BitVec.add_zero]
        rfl)
  change ProtectedFrame c.footprint c.entry s56 at f56
  change s56.regs.get? .PC = some (atSite c.base 56) at p56
  have x1056 : s56.regs.get? .x10 = some c.buffers.input := by
    dsimp only [s50, s52, s56]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg, readyReg, e.input, e.output, e.length, e.ra]
  obtain ⟨t56, f60, p60⟩ := loadTrace (instr := .LOAD (16, r 10, r 14, true, 4)) (dst := .x14)
    (dstReg := r 14) (imm := 16) (unsigned := true) (n := 4) (inputOff := 16)
    e f56 p56 x1056 (by decide)
    (by refine .full _ (by decide) ?_
        rw [wordAt c.mapping c.base 56 (by decide),
          show BitVec.append (halfword 58) (halfword 56) = 0x01056703#32 by decide]
        exact decode56 _ (noLanding e f56))
    (by decide) (by decide) (by decide) rfl rfl (by simp [ScratchRegister]) (by decide)
    rfl (fun value t => write14 t value)
    (by simp only [observeAt, p56, Bind.bind, Option.bind, offsetAt c.base 56 (by decide)]
        rw [x1056]
        rfl)
  change ProtectedFrame c.footprint c.entry s60 at f60
  change s60.regs.get? .PC = some (atSite c.base 60) at p60
  have x1160 : s60.regs.get? .x11 = some c.buffers.output := by
    dsimp only [s50, s52, s56, s60]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg, readyReg, e.input, e.output, e.length, e.ra]
  have x1460 : s60.regs.get? .x14 = some (ipWord c 16 4 true) := by
    dsimp only [s50, s52, s56, s60]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg, readyReg, e.input, e.output, e.length, e.ra]
  obtain ⟨t60, f62, p62⟩ := outputTrace (instr := .C_SW (1, .Cregidx 3, .Cregidx 6)) (src := r 14)
    (imm := 4) (n := 4) (outputOff := 4) e f60 p60 x1160 (by decide)
    (.compressed _ (by decide) (decode60 _ (zca_of_frame f60 e.misa)))
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (read14 _ _ (stageRead x1460 (by decide)))
    (by simp only [observeAt, p60, Bind.bind, Option.bind, offsetAt c.base 60 (by decide)]
        rw [x1160]
        rfl)
  change ProtectedFrame c.footprint c.entry s62 at f62
  change s62.regs.get? .PC = some (atSite c.base 62) at p62
  obtain ⟨t62, f64, p64⟩ := familyLiteral (val := 16) e f62 p62 (by decide)
    (.compressed _ (by decide) (decode62 _ (zca_of_frame f62 e.misa)))
    (by simp only [observeAt, p62, Bind.bind, Option.bind, offsetAt c.base 62 (by decide)]
        rfl)
  change ProtectedFrame c.footprint c.entry s64 at f64
  change s64.regs.get? .PC = some (atSite c.base 64) at p64
  have x1264 : s64.regs.get? .x12 = some c.buffers.length := by
    dsimp only [s50, s52, s56, s60, s62, s64]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg, readyReg, e.input, e.output, e.length, e.ra]
  have x1464 : s64.regs.get? .x14 = some 16#64 := by
    dsimp only [s50, s52, s56, s60, s62, s64]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg, readyReg, e.input, e.output, e.length, e.ra]
  obtain ⟨t64, f66, p66⟩ := lengthTrace e f64 p64 x1264 x1464 (by decide) (by decide)
    (by simp only [observeAt, p64, Bind.bind, Option.bind, offsetAt c.base 64 (by decide)]
        rw [x1264]
        rfl)
  change ProtectedFrame c.footprint c.entry s66 at f66
  change s66.regs.get? .PC = some (atSite c.base 66) at p66
  obtain ⟨t66, f68, p68⟩ := statusTrace e f66 p66 (by decide) (by decide)
    (by simp only [observeAt, p66, Bind.bind, Option.bind, offsetAt c.base 66 (by decide)]
        rfl)
  change ProtectedFrame c.footprint c.entry s68 at f68
  change s68.regs.get? .PC = some (atSite c.base 68) at p68
  have x168 : s68.regs.get? .x1 = some c.target := by
    dsimp only [s50, s52, s56, s60, s62, s64, s66, s68]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg, readyReg, e.input, e.output, e.length, e.ra]
  have t68 := returnTrace e f68 p68 x168 (by decide) (by decide)
    (by simp only [observeAt, p68, Bind.bind, Option.bind, offsetAt c.base 68 (by decide)]
        rfl)
  exact t50.append (t52.append (t56.append (t60.append (t62.append (t64.append (t66.append (t68)))))))

def finishipv6 (c : Context) : RAMMachine :=
  let s70 := branchStep c (familyReady c .ipv6) .ipv6
  let s72 := registerStep c s70 70 2 .x14 10#64
  let s76 := storeStep c s72 72 4 (c.physicalOutput + 0#64) 2 10#64
  let s78 := registerStep c s76 76 2 .x14 (ipWord c 16 8 false)
  let s80 := registerStep c s78 78 2 .x15 (ipWord c 24 8 false)
  let s82 := storeStep c s80 80 2 (c.physicalOutput + 8#64) 8 (ipWord c 16 8 false)
  let s84 := storeStep c s82 82 2 (c.physicalOutput + 16#64) 8 (ipWord c 24 8 false)
  let s86 := registerStep c s84 84 2 .x14 28#64
  let s88 := storeStep c s86 86 2 c.physicalLength 8 28#64
  let s90 := registerStep c s88 88 2 .x10 0
  let s92 := returned c s90 90
  s92

set_option linter.unusedSimpArgs false in
private theorem fetchedipv6 {c : Context} (e : Entry c .ipv6) :
    Fetched c.base (branchStep c (familyReady c .ipv6) .ipv6)
      [pureEvent c 70, storeEvent c 72 (c.buffers.output + 0#64) 2,
       loadEvent c 76 16 8, loadEvent c 78 24 8,
       storeEvent c 80 (c.buffers.output + 8#64) 8, storeEvent c 82 (c.buffers.output + 16#64) 8,
       pureEvent c 84, storeEvent c 86 c.buffers.length 8,
       pureEvent c 88, pureEvent c 90] (finishipv6 c) := by
  let s70 := branchStep c (familyReady c .ipv6) .ipv6
  let s72 := registerStep c s70 70 2 .x14 10#64
  let s76 := storeStep c s72 72 4 (c.physicalOutput + 0#64) 2 10#64
  let s78 := registerStep c s76 76 2 .x14 (ipWord c 16 8 false)
  let s80 := registerStep c s78 78 2 .x15 (ipWord c 24 8 false)
  let s82 := storeStep c s80 80 2 (c.physicalOutput + 8#64) 8 (ipWord c 16 8 false)
  let s84 := storeStep c s82 82 2 (c.physicalOutput + 16#64) 8 (ipWord c 24 8 false)
  let s86 := registerStep c s84 84 2 .x14 28#64
  let s88 := storeStep c s86 86 2 c.physicalLength 8 28#64
  let s90 := registerStep c s88 88 2 .x10 0
  let s92 := returned c s90 90
  obtain ⟨_, f70, p70⟩ := fetchedFamily e
  change ProtectedFrame c.footprint c.entry s70 at f70
  change s70.regs.get? .PC = some (atSite c.base 70) at p70
  obtain ⟨t70, f72, p72⟩ := familyLiteral (val := 10) e f70 p70 (by decide)
    (.compressed _ (by decide) (decode70 _ (zca_of_frame f70 e.misa)))
    (by simp only [observeAt, p70, Bind.bind, Option.bind, offsetAt c.base 70 (by decide)]
        rfl)
  change ProtectedFrame c.footprint c.entry s72 at f72
  change s72.regs.get? .PC = some (atSite c.base 72) at p72
  have x1172 : s72.regs.get? .x11 = some c.buffers.output := by
    dsimp only [s70, s72]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg, readyReg, e.input, e.output, e.length, e.ra]
  have x1472 : s72.regs.get? .x14 = some 10#64 := by
    dsimp only [s70, s72]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg, readyReg, e.input, e.output, e.length, e.ra]
  obtain ⟨t72, f76, p76⟩ := outputTrace (instr := .STORE (0, r 14, r 11, 2)) (src := r 14)
    (imm := 0) (n := 2) (outputOff := 0) e f72 p72 x1172 (by decide)
    (by refine .full _ (by decide) ?_
        rw [wordAt c.mapping c.base 72 (by decide),
          show BitVec.append (halfword 74) (halfword 72) = 0x00e59023#32 by decide]
        exact decode52 _ (noLanding e f72))
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (read14 _ _ (stageRead x1472 (by decide)))
    (by simp only [observeAt, p72, Bind.bind, Option.bind, offsetAt c.base 72 (by decide)]
        rw [x1172]
        change _ = some (storeEvent c 72 (c.buffers.output + 0#64) 2)
        rw [BitVec.add_zero]
        rfl)
  change ProtectedFrame c.footprint c.entry s76 at f76
  change s76.regs.get? .PC = some (atSite c.base 76) at p76
  have x1076 : s76.regs.get? .x10 = some c.buffers.input := by
    dsimp only [s70, s72, s76]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg, readyReg, e.input, e.output, e.length, e.ra]
  obtain ⟨t76, f78, p78⟩ := loadTrace (instr := .C_LD (2, .Cregidx 2, .Cregidx 6)) (dst := .x14)
    (dstReg := r 14) (imm := 16) (unsigned := false) (n := 8) (inputOff := 16)
    e f76 p76 x1076 (by decide)
    (.compressed _ (by decide) (decode76 _ (zca_of_frame f76 e.misa)))
    (by decide) (by decide) (by decide) rfl rfl (by simp [ScratchRegister]) (by decide)
    rfl (fun value t => write14 t value)
    (by simp only [observeAt, p76, Bind.bind, Option.bind, offsetAt c.base 76 (by decide)]
        rw [x1076]
        rfl)
  change ProtectedFrame c.footprint c.entry s78 at f78
  change s78.regs.get? .PC = some (atSite c.base 78) at p78
  have x1078 : s78.regs.get? .x10 = some c.buffers.input := by
    dsimp only [s70, s72, s76, s78]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg, readyReg, e.input, e.output, e.length, e.ra]
  obtain ⟨t78, f80, p80⟩ := loadTrace (instr := .C_LD (3, .Cregidx 2, .Cregidx 7)) (dst := .x15)
    (dstReg := r 15) (imm := 24) (unsigned := false) (n := 8) (inputOff := 24)
    e f78 p78 x1078 (by decide)
    (.compressed _ (by decide) (decode78 _ (zca_of_frame f78 e.misa)))
    (by decide) (by decide) (by decide) rfl rfl (by simp [ScratchRegister]) (by decide)
    rfl (fun value t => write15 t value)
    (by simp only [observeAt, p78, Bind.bind, Option.bind, offsetAt c.base 78 (by decide)]
        rw [x1078]
        rfl)
  change ProtectedFrame c.footprint c.entry s80 at f80
  change s80.regs.get? .PC = some (atSite c.base 80) at p80
  have x1180 : s80.regs.get? .x11 = some c.buffers.output := by
    dsimp only [s70, s72, s76, s78, s80]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg, readyReg, e.input, e.output, e.length, e.ra]
  have x1480 : s80.regs.get? .x14 = some (ipWord c 16 8 false) := by
    dsimp only [s70, s72, s76, s78, s80]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg, readyReg, e.input, e.output, e.length, e.ra]
  obtain ⟨t80, f82, p82⟩ := outputTrace (instr := .C_SD (1, .Cregidx 3, .Cregidx 6)) (src := r 14)
    (imm := 8) (n := 8) (outputOff := 8) e f80 p80 x1180 (by decide)
    (.compressed _ (by decide) (decode80 _ (zca_of_frame f80 e.misa)))
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (read14 _ _ (stageRead x1480 (by decide)))
    (by simp only [observeAt, p80, Bind.bind, Option.bind, offsetAt c.base 80 (by decide)]
        rw [x1180]
        rfl)
  change ProtectedFrame c.footprint c.entry s82 at f82
  change s82.regs.get? .PC = some (atSite c.base 82) at p82
  have x1182 : s82.regs.get? .x11 = some c.buffers.output := by
    dsimp only [s70, s72, s76, s78, s80, s82]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg, readyReg, e.input, e.output, e.length, e.ra]
  have x1582 : s82.regs.get? .x15 = some (ipWord c 24 8 false) := by
    dsimp only [s70, s72, s76, s78, s80, s82]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg, readyReg, e.input, e.output, e.length, e.ra]
  obtain ⟨t82, f84, p84⟩ := outputTrace (instr := .C_SD (2, .Cregidx 3, .Cregidx 7)) (src := r 15)
    (imm := 16) (n := 8) (outputOff := 16) e f82 p82 x1182 (by decide)
    (.compressed _ (by decide) (decode82 _ (zca_of_frame f82 e.misa)))
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (read15 _ _ (stageRead x1582 (by decide)))
    (by simp only [observeAt, p82, Bind.bind, Option.bind, offsetAt c.base 82 (by decide)]
        rw [x1182]
        rfl)
  change ProtectedFrame c.footprint c.entry s84 at f84
  change s84.regs.get? .PC = some (atSite c.base 84) at p84
  obtain ⟨t84, f86, p86⟩ := familyLiteral (val := 28) e f84 p84 (by decide)
    (.compressed _ (by decide) (decode84 _ (zca_of_frame f84 e.misa)))
    (by simp only [observeAt, p84, Bind.bind, Option.bind, offsetAt c.base 84 (by decide)]
        rfl)
  change ProtectedFrame c.footprint c.entry s86 at f86
  change s86.regs.get? .PC = some (atSite c.base 86) at p86
  have x1286 : s86.regs.get? .x12 = some c.buffers.length := by
    dsimp only [s70, s72, s76, s78, s80, s82, s84, s86]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg, readyReg, e.input, e.output, e.length, e.ra]
  have x1486 : s86.regs.get? .x14 = some 28#64 := by
    dsimp only [s70, s72, s76, s78, s80, s82, s84, s86]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg, readyReg, e.input, e.output, e.length, e.ra]
  obtain ⟨t86, f88, p88⟩ := lengthTrace e f86 p86 x1286 x1486 (by decide) (by decide)
    (by simp only [observeAt, p86, Bind.bind, Option.bind, offsetAt c.base 86 (by decide)]
        rw [x1286]
        rfl)
  change ProtectedFrame c.footprint c.entry s88 at f88
  change s88.regs.get? .PC = some (atSite c.base 88) at p88
  obtain ⟨t88, f90, p90⟩ := statusTrace e f88 p88 (by decide) (by decide)
    (by simp only [observeAt, p88, Bind.bind, Option.bind, offsetAt c.base 88 (by decide)]
        rfl)
  change ProtectedFrame c.footprint c.entry s90 at f90
  change s90.regs.get? .PC = some (atSite c.base 90) at p90
  have x190 : s90.regs.get? .x1 = some c.target := by
    dsimp only [s70, s72, s76, s78, s80, s82, s84, s86, s88, s90]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg, readyReg, e.input, e.output, e.length, e.ra]
  have t90 := returnTrace e f90 p90 x190 (by decide) (by decide)
    (by simp only [observeAt, p90, Bind.bind, Option.bind, offsetAt c.base 90 (by decide)]
        rfl)
  exact t70.append (t72.append (t76.append (t78.append (t80.append (t82.append (t84.append (t86.append (t88.append (t90)))))))))

theorem patchLookup (s : RAMMachine) (base : Address) (n : Nat)
    (value : BitVec (8 * n)) (a : Address) (hn : n ≤ 2^64) :
    (patch s base (n := n) value).mem[a.toNat]? =
      if (a - base).toNat < n then some (value.extractLsb' (8 * (a - base).toNat) 8)
        else s.mem[a.toNat]? := by
  let index := (a - base).toNat
  have addr : a = base + BitVec.ofNat 64 index := by
    rw [show BitVec.ofNat 64 index = a - base from by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq],
      BitVec.add_comm base, BitVec.sub_add_cancel]
  have loop (indices : List Nat) (m : RAMMachine) (bound : ∀ j ∈ indices, j < n) :
      (indices.foldl (fun q i => patchRAM q (base + BitVec.ofNat 64 i)
        (value.extractLsb' (8 * i) 8)) m).mem[a.toNat]? =
      if index ∈ indices then some (value.extractLsb' (8 * index) 8) else m.mem[a.toNat]? := by
    induction indices generalizing m with
    | nil => simp
    | cons j tail ih =>
      simp only [List.foldl_cons]
      rw [ih _ (fun k hk => bound k (by simp [hk]))]
      by_cases tailHas : index ∈ tail
      · simp [tailHas]
      · by_cases same : index = j
        · rw [if_neg tailHas, if_pos (by simp [same])]
          simpa only [← same, ← addr] using patchRAM_at m (base + BitVec.ofNat 64 j)
            (value.extractLsb' (8 * j) 8)
        · rw [if_neg tailHas, if_neg (by simp [same, tailHas])]
          apply patchRAM_outside
          intro q
          apply same
          have q' := BitVec.eq_of_toNat_eq q
          rw [addr, BitVec.add_right_inj] at q'
          have iFit : index < 2^64 := (a - base).isLt
          have jFit : j < 2^64 := Nat.lt_of_lt_of_le (bound j (by simp)) hn
          simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt iFit, Nat.mod_eq_of_lt jFit] using
            congrArg BitVec.toNat q'
  simpa only [List.mem_range] using loop (List.range n) s (fun i h => List.mem_range.mp h)

theorem patchOutside (s : RAMMachine) (base : Address) (n : Nat)
    (value : BitVec (8 * n)) (a : Address) (hn : n ≤ 2^64) (outside : ¬ Within base n a) :
    (patch s base (n := n) value).mem[a.toNat]? = s.mem[a.toNat]? := by
  rw [patchLookup s base n value a hn, if_neg]
  intro h
  exact outside ⟨_, h, by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm base, BitVec.sub_add_cancel]⟩

theorem subOffset (base : Address) (offset i : Nat) (hi : i < 2^64) :
    ((base + BitVec.ofNat 64 i) - (base + BitVec.ofNat 64 offset)).toNat =
      (i + 2^64 - (offset % 2^64)) % 2^64 := by
  have eq : (base + BitVec.ofNat 64 i) - (base + BitVec.ofNat 64 offset) =
      BitVec.ofNat 64 i - BitVec.ofNat 64 offset := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    rw [← BitVec.add_assoc, BitVec.add_comm _ base, BitVec.add_assoc, BitVec.sub_add_cancel]
  rw [eq, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
  congr 1
  omega

theorem outsideOutputPatch {base a : Address} {off n : Nat}
    (outside : ¬ Within base 32 a) (bound : off + n ≤ 32) :
    ¬ Within (base + BitVec.ofNat 64 off) n a := by
  rintro ⟨i, hi, eq⟩
  exact outside ⟨off + i, by omega, eq.trans (atSite_advance base off i)⟩

theorem normalResult (c : Context) (family : Family) :
    NormalReturn c (match family with | .ipv4 => finishipv4 c | .ipv6 => finishipv6 c) := by
  cases family
  all_goals
    refine ⟨read_put _ .PC _, ?_, ?_⟩
    · simp (disch := decide) only [finishipv4, finishipv6, returnedReg, registerStepValue, status]
    · intro reg pc next s10 s13 s14 s15 s16
      simp only [finishipv4, finishipv6, returnedReg _ _ _ _ pc next,
        registerStepReg _ _ _ _ _ _ _ pc next s10, registerStepReg _ _ _ _ _ _ _ pc next s14,
        registerStepReg _ _ _ _ _ _ _ pc next s15, storeStepReg _ _ _ _ _ _ _ _ pc next,
        readyReg _ _ _ pc next s13 s14 s16]

theorem fetchedResult {c : Context} {family : Family} (e : Entry c family) :
    Fetched c.base c.entry (expectedTrace c family)
      (match family with | .ipv4 => finishipv4 c | .ipv6 => finishipv6 c) := by
  obtain ⟨clear, _, _, _⟩ := fetched_clear e
  obtain ⟨port, _, _⟩ := fetchedPort e
  obtain ⟨store, _, _⟩ := fetchedPortStore e
  obtain ⟨branch, _, _⟩ := fetchedFamily e
  cases family
  · simpa only [expectedTrace, clearEvent, atSite, loadEvent, pureEvent, storeEvent,
      BitVec.add_zero, List.append_nil, List.cons_append] using
      (clear.append (port.append (store.append (branch.append (fetchedipv4 e)))))
  · simpa only [expectedTrace, clearEvent, atSite, loadEvent, pureEvent, storeEvent,
      BitVec.add_zero, List.append_nil, List.cons_append] using
      (clear.append (port.append (store.append (branch.append (fetchedipv6 e)))))

private theorem packedBit (m : LinuxMapping) (p : Address) (n byte i : Nat)
    (within : byte < n) (bit : i < 8) :
    (mappedBytes m p n).getLsbD (8 * byte + i) = (m.byteAt (p + BitVec.ofNat 64 byte)).getLsbD i := by
  induction n generalizing p byte with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have first : byte = 0 := by omega
      subst byte
      simp [mappedBytes]
    | succ n =>
      change (mappedBytes m (p + 1#64) (n + 1) ++ m.byteAt p).getLsbD (8 * byte + i) = _
      rw [BitVec.getLsbD_append]
      cases byte with
      | zero => simp [bit]
      | succ byte =>
        have above : ¬8 * (byte + 1) + i < 8 := by omega
        have left : 8 * (byte + 1) + i - 8 = 8 * byte + i := by omega
        simp only [above, if_false, left]
        rw [ih _ _ (by omega), BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, Nat.add_comm 1 byte]

theorem ipOctet (c : Context) (offset n i : Nat) (unsigned : Bool)
    (inside : i < n) (width : n = 4 ∨ n = 8) :
    ((ipWord c offset n unsigned).extractLsb' 0 (8 * n)).extractLsb' (8 * i) 8 =
      c.mapping.byteAt (c.buffers.input + BitVec.ofNat 64 (offset + i)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit h
  have lim : 8 * i + bit < 8 * n := by omega
  have lim64 : 8 * i + bit < 64 := by rcases width with rfl | rfl <;> omega
  have eq := packedBit c.mapping (c.buffers.input + BitVec.ofNat 64 offset) n i bit inside h
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  unfold ipWord extend_value
  cases unsigned
  · change (((mappedBytes c.mapping (c.buffers.input + BitVec.ofNat 64 offset) n).signExtend 64).extractLsb'
        0 (8 * n) |>.extractLsb' (8 * i) 8 |>.getLsbD bit) = _
    simp only [BitVec.getLsbD_extractLsb', h, decide_true, Bool.true_and, Nat.zero_add, lim,
      BitVec.getLsbD_signExtend, lim64, lim, if_true]
    exact eq
  · change (((mappedBytes c.mapping (c.buffers.input + BitVec.ofNat 64 offset) n).zeroExtend 64).extractLsb'
        0 (8 * n) |>.extractLsb' (8 * i) 8 |>.getLsbD bit) = _
    simp only [BitVec.getLsbD_extractLsb', h, decide_true, Bool.true_and, Nat.zero_add, lim,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth, lim64]
    exact eq

theorem swappedPort (high low : BitVec 8) :
    (portSwapped ((high ++ low).zeroExtend 64)).extractLsb' 0 16 = low ++ high := by
  let word : BitVec 64 := BitVec.zeroExtend 64 (BitVec.append high low)
  change (BitVec.or ((BitVec.ushiftRight word 8).and 255#64)
    (BitVec.shiftLeft (word.and 255#64) 8)).extractLsb' 0 16 = BitVec.append low high
  dsimp only [word]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases16 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases cases16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [BitVec.zeroExtend]
  all_goals change (high ++ low)[_] = (low ++ high)[_]
  all_goals rw [BitVec.getElem_append, BitVec.getElem_append] <;> simp

theorem ethPort (high low : BitVec 8) :
    (EthLib.Base.ByteOrder.toBE 2 (high ++ low).toNat).toArray.toList =
      [UInt8.ofBitVec high, UInt8.ofBitVec low] := by
  have pack : (high ++ low).toNat = high.toNat * 256 + low.toNat := by
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt low.isLt]
    simp [Nat.shiftLeft_eq]
  have hi := high.isLt
  have lo := low.isLt
  simp [EthLib.Base.ByteOrder.toBE, EthLib.Base.ByteOrder.toBE.go]
  constructor <;> apply UInt8.toNat_inj.mp <;> simp [pack] <;> omega

theorem portResult (c : Context) :
    (portSwapped (portWord c)).extractLsb' 0 16 =
      c.mapping.byteAt (c.buffers.input + 8) ++ c.mapping.byteAt (c.buffers.input + 9) :=
  swappedPort _ _

def clearMemory (c : Context) : RAMMachine :=
  let s := patch c.entry (c.physicalOutput + 0#64) (n := 8) 0
  let s := patch s (c.physicalOutput + 8#64) (n := 8) 0
  let s := patch s (c.physicalOutput + 16#64) (n := 8) 0
  patch s (c.physicalOutput + 24#64) (n := 8) 0

def outputMemory (c : Context) (family : Family) : RAMMachine :=
  let s := patch (clearMemory c) (c.physicalOutput + 2#64) (n := 2)
    ((portSwapped (portWord c)).extractLsb' 0 16)
  match family with
  | .ipv4 =>
    let s := patch s (c.physicalOutput + 0#64) (n := 2) (2#16)
    patch s (c.physicalOutput + 4#64) (n := 4) ((ipWord c 16 4 true).extractLsb' 0 32)
  | .ipv6 =>
    let s := patch s (c.physicalOutput + 0#64) (n := 2) (10#16)
    let s := patch s (c.physicalOutput + 8#64) (n := 8) ((ipWord c 16 8 false).extractLsb' 0 64)
    patch s (c.physicalOutput + 16#64) (n := 8) ((ipWord c 24 8 false).extractLsb' 0 64)

def resultMemory (c : Context) (family : Family) : RAMMachine :=
  patch (outputMemory c family) c.physicalLength (n := 8) (BitVec.ofNat 64 (nativeLength family))

theorem resultMemEq (c : Context) (family : Family) :
    (match family with | .ipv4 => finishipv4 c | .ipv6 => finishipv6 c).mem =
      (resultMemory c family).mem := by
  cases family <;> rfl

end Quic.ShellSockaddr.RISCV64

#print axioms Quic.ShellSockaddr.RISCV64.fetched_clear

#print axioms Quic.ShellSockaddr.RISCV64.swappedPort
