import Expected.QuicShellAddressRISCV64
import Proofs.RISCV64WordRAM
import Proofs.QuicShellAddressRISCV64Decode
import Proofs.QuicShellSockaddrRISCV64RAM
import Proofs.QuicShellAddressRISCV64Effects
import Proofs.QuicRefStreamRVReads

noncomputable section

namespace Quic.ShellAddress.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM hiding Address
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.WordRAM
open Quic.ShellSockaddr (Address TraceEvent Within Family status nativeFamily nativeLength)
open Quic.ShellSockaddr.RISCV64 (patch WriteGrant read executeStore registerWrite
  virtualWrite2 virtualWrite4 virtualWrite8)
open Quic.RefStream.RISCV64 (registerWidth2Read)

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
    (idx : (outputOff, 8) ∈ [(0,8),(8,8),(16,8),(24,8),(16,4)])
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
    exact e.stores u fu outputOff 8 idx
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
    (site : off = 0 ∨ off = 4 ∨ off = 8) :
    observeAt c.base s = some (clearEvent c off (2 * off + 8)) := by
  unfold observeAt
  rw [pc]
  simp only [Bind.bind, Option.bind]
  have eq := offsetAt c.base off (by rcases site with rfl | rfl | rfl <;> decide)
  rw [eq]
  rcases site with rfl | rfl | rfl <;> rw [ptr] <;> rfl

private theorem noLanding {c : Context} {family : Family} {s : RAMMachine} (e : Entry c family)
    (f : ProtectedFrame c.footprint c.entry s) : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s :=
  landing_disabled_of_frame f e.misa e.supervisor e.machine e.privilege

private def cleared (c : Context) : RAMMachine :=
  let s0 := clearState c c.entry 0 8
  let s1 := clearState c s0 4 16
  clearState c s1 8 24

/-- Fetches and executes the three initial doubleword stores. -/
theorem fetched_clear {c : Context} {family : Family} (e : Entry c family) :
    Fetched c.base c.entry [clearEvent c 0 8, clearEvent c 4 16, clearEvent c 8 24] (cleared c) ∧
    ProtectedFrame c.footprint c.entry (cleared c) ∧
    (cleared c).regs.get? .PC = some (atSite c.base 12) ∧
    (cleared c).regs.get? .x11 = some c.buffers.output := by
  have fr := frame_refl c.footprint c.entry
  have pc : c.entry.regs.get? .PC = some (atSite c.base 0) := by
    simpa [atSite] using e.pc
  obtain ⟨t0, f0, p0, o0⟩ := stepClear e fr pc e.output (by decide) (outputOff := 8)
    (by decide) (by decide) (by decide) rfl rfl
    (by rw [show BitVec.append (highHalf c.mapping c.base 0) (halfword 0) = 0x0005b423#32 by
        rw [highHalf, if_pos (by decide : 0 + 4 ≤ bytes.length)]
        decide +kernel]
        exact decode0 _ (noLanding e fr)) (observeClear c _ 0 pc e.output (by decide))
  obtain ⟨t1, f1, p1, o1⟩ := stepClear e f0 p0 o0 (by decide) (outputOff := 16)
    (by decide) (by decide) (by decide) rfl rfl
    (by rw [show BitVec.append (highHalf c.mapping c.base 4) (halfword 4) = 0x0005b823#32 by
        rw [highHalf, if_pos (by decide : 4 + 4 ≤ bytes.length)]
        decide +kernel]
        exact decode4 _ (noLanding e f0)) (observeClear c _ 4 p0 o0 (by decide))
  obtain ⟨t2, f2, p2, o2⟩ := stepClear e f1 p1 o1 (by decide) (outputOff := 24)
    (by decide) (by decide) (by decide) rfl rfl
    (by rw [show BitVec.append (highHalf c.mapping c.base 8) (halfword 8) = 0x0005bc23#32 by
        rw [highHalf, if_pos (by decide : 8 + 4 ≤ bytes.length)]
        decide +kernel]
        exact decode8 _ (noLanding e f1)) (observeClear c _ 8 p1 o1 (by decide))
  exact ⟨t0.append (t1.append t2), f2, p2, o2⟩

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
    (slot : (off, n) ∈ [(0,2),(2,2)] ++ (if family = .ipv4 then [(4,4)] else [(8,8),(16,8)]))
    (width : n = 2 ∨ n = 4 ∨ n = 8) (bound : off % n = 0) :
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
  have al := e.buffers.inputExtent.1
  have bd := e.buffers.inputExtent.2
  have within : off + n ≤ nativeLength family := by
    cases family <;> simp [nativeLength] at slot ⊢ <;> omega
  have add : a.toNat = c.buffers.input.toNat + off := by
    simp only [a, BitVec.toNat_add,BitVec.toNat_ofNat]
    have : 0 < n := by omega
    rw [Nat.mod_eq_of_lt (by omega : off < 2^64), Nat.mod_eq_of_lt (by omega)]
  rcases width with rfl | rfl | rfl
  · exact registerWidth2Read (r 10) (read10 s _ ptr) transform' bits mode status' mp user mode' grant'
      (show a.toNat % 2 = 0 by omega)
  · exact registerWidth4Read (r 10) (read10 s _ ptr) transform' bits mode status' mp user mode' grant'
      (show a.toNat % 4 = 0 by omega)
  · exact registerWordRead (r 10) (read10 s _ ptr) transform' bits mode status' mp user mode' grant'
      (show a.toNat % 8 = 0 by omega)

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
    (slot : (offset, n) ∈ [(0,2),(2,2)] ++ (if family = .ipv4 then [(4,4)] else [(8,8),(16,8)]))
    (width : n = 2 ∨ n = 4 ∨ n = 8) (aligned : offset % n = 0)
    (dst : regidx) (unsigned : Bool)
    (write : (wX_bits dst (extend_value unsigned
      (mappedBytes c.mapping (c.buffers.input + BitVec.ofNat 64 offset) n))).run s = .ok () t) :
    (execute_LOAD imm (r 10) dst unsigned n).run s = .ok (.Retire_Success ()) t := by
  have supported : (n ≤b LeanRV64D.Functions.xlen_bytes) = true := by
    rcases width with rfl | rfl | rfl <;> decide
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

private theorem loadTrace {c : Context} {family : Family} {s : RAMMachine}
    {off w n inputOff : Nat} {instr : instruction} {dst : Register} {dstReg : regidx}
    {unsigned : Bool} {imm : BitVec 12}
    (e : Entry c family) (frame : ProtectedFrame c.footprint c.entry s)
    (pc : s.regs.get? .PC = some (atSite c.base off))
    (input : s.regs.get? .x10 = some c.buffers.input)
    (site : off ∈ offsets) (decoded : DecodedAt c s off w instr)
    (slot : (inputOff, n) ∈ [(0,2),(2,2)] ++ (if family = .ipv4 then [(4,4)] else [(8,8),(16,8)]))
    (size : n = 2 ∨ n = 4 ∨ n = 8) (aligned : inputOff % n = 0)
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
    (slot : (outputOff, n) ∈ [(0,8),(8,8),(16,8),(24,8),(16,4)])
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
    (read11 _ _ (stageRead output (by decide))) read (e.stores _ sf outputOff n slot) size
    (alignedWithin _ outputOff n e.buffers.outputExtent.1 divides aligned)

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
    exact decode54 _ (zca_of_frame frame e.misa)
  have f := frameStage frame off 2
  have effect : (executeSite (.C_JR (r 1))).run u = .ok (.Retire_Success ()) (put u .nextPC c.target) :=
    return_to_link u _ _ (stageRead ra (by decide)) (read_put s .nextPC _) e.returnAligned
      (zca_of_frame f e.misa) (noLanding e f)
  exact .next observed (retireAt e frame pc site decoded effect (read_put u .nextPC _)) (.done _)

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
  exact decode52 _ (zca_of_frame frame e.misa)

private def branchDst : Family → Nat
  | .ipv4 => 42
  | .ipv6 => 56

private def branchNext (c : Context) (s : RAMMachine) : Family → RAMMachine
  | .ipv4 => s
  | .ipv6 => put s .nextPC (atSite c.base 56)

private def branchStep (c : Context) (s : RAMMachine) (family : Family) : RAMMachine :=
  put (branchNext c (stage c s 38 4) family) .PC (atSite c.base (branchDst family))

private theorem branchStepReg (c : Context) (s : RAMMachine) (family : Family)
    (reg : Register) (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (branchStep c s family).regs.get? reg = s.regs.get? reg := by
  cases family <;> simp only [branchStep, branchNext, stage, read_put_other _ _ _ _ pc,
    read_put_other _ _ _ _ next]

private theorem branchEffect {c : Context} {family : Family} {s : RAMMachine}
    (e : Entry c family) (f : ProtectedFrame c.footprint c.entry s)
    (pc : s.regs.get? .PC = some (atSite c.base 38))
    (a : (rX_bits (r 14)).run s = .ok (10#64) s)
    (b : (rX_bits (r 13)).run s = .ok (BitVec.ofNat 64 (nativeFamily .linux family)) s) :
    (execute_BTYPE 18 (r 14) (r 13) .BEQ).run s =
      .ok (.Retire_Success ()) (branchNext c s family) := by
  cases family with
  | ipv4 =>
    have ne : (BitVec.ofNat 64 (nativeFamily .linux .ipv4) == 10#64) = false := by decide
    simp only [execute_BTYPE, run_bind, a, b, ne, Bool.false_eq_true, if_false, run_pure]
    rfl
  | ipv6 =>
    have eq : (BitVec.ofNat 64 (nativeFamily .linux .ipv6) == 10#64) = true := by decide
    have step : atSite c.base 38 + sign_extend (m := 64) (18#13) = atSite c.base 56 :=
      atSite_advance c.base 38 18
    simp only [execute_BTYPE, run_bind, run_pure, a, b, eq, if_true, run_read s .PC _ pc]
    change (jump_to (atSite c.base 38 + sign_extend (m := 64) (18#13))).run s = _
    rw [step]
    exact permit_jump s _ (e.alignedCode 56 (by decide)) (zca_of_frame f e.misa)


def loadValue (c : Context) (off n : Nat) (unsigned : Bool) : Address :=
  extend_value unsigned (mappedBytes c.mapping (c.buffers.input + BitVec.ofNat 64 off) n)

private def portWord (c : Context) := loadValue c 2 2 true

def portValue (c : Context) : Address :=
  let p := portWord c
  (p >>> (8 : Nat)) ||| ((p &&& 255#64) <<< (8 : Nat))


private def dispatch (c : Context) (family : Family) : RAMMachine :=
  let s12 := cleared c
  let s16 := registerStep c s12 12 4 .x12 (portWord c)
  let s20 := registerStep c s16 16 4 .x13 (portWord c >>> (8 : Nat))
  let s24 := registerStep c s20 20 4 .x14 (portWord c &&& 255#64)
  let s26 := registerStep c s24 24 2 .x14 ((portWord c &&& 255#64) <<< (8 : Nat))
  let s30 := registerStep c s26 26 4 .x12 (portValue c)
  let s32 := storeStep c s30 30 2 (c.physicalOutput + 8) 8 (portValue c)
  let s36 := registerStep c s32 32 4 .x13 (loadValue c 0 2 true)
  let s38 := registerStep c s36 36 2 .x14 10#64
  branchStep c s38 family


private theorem fetchedDispatch {c : Context} {family : Family} (e : Entry c family) :
    Fetched c.base (cleared c) [loadEvent c 12 2 2, pureEvent c 16, pureEvent c 20,
      pureEvent c 24, pureEvent c 26, storeEvent c 30 (c.buffers.output + 8) 8,
      loadEvent c 32 0 2, pureEvent c 36, pureEvent c 38] (dispatch c family) ∧
    ProtectedFrame c.footprint c.entry (dispatch c family) ∧
    (dispatch c family).regs.get? .PC = some (atSite c.base (branchDst family)) := by
  let s12 := cleared c
  let s16 := registerStep c s12 12 4 .x12 (portWord c)
  let s20 := registerStep c s16 16 4 .x13 (portWord c >>> (8 : Nat))
  let s24 := registerStep c s20 20 4 .x14 (portWord c &&& 255#64)
  let s26 := registerStep c s24 24 2 .x14 ((portWord c &&& 255#64) <<< (8 : Nat))
  let s30 := registerStep c s26 26 4 .x12 (portValue c)
  let s32 := storeStep c s30 30 2 (c.physicalOutput + 8) 8 (portValue c)
  let s36 := registerStep c s32 32 4 .x13 (loadValue c 0 2 true)
  let s38 := registerStep c s36 36 2 .x14 10#64
  obtain ⟨_,f12,p12,_⟩ := fetched_clear e
  have x10_12 : s12.regs.get? .x10 = some c.buffers.input := by
    dsimp only [s12]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg,
      clearedReg, e.input, e.output, e.ra]
  obtain ⟨t12, f16, p16⟩ := loadTrace (instr := .LOAD (2, r 10, r 12, true, 2)) (dst := .x12)
    (dstReg := r 12) (imm := 2) (unsigned := true) (n := 2) (inputOff := 2)
    e f12 p12 x10_12 (by decide)
    (by refine .full _ (by decide) ?_
        rw [wordAt c.mapping c.base 12 (by decide),
          show BitVec.append (halfword 14) (halfword 12) = 0x00255603#32 by decide]
        exact decode12 _ (noLanding e f12))
    (by simp) (by decide) (by decide) rfl rfl (by simp [ScratchRegister]) (by decide)
    rfl (fun value t => write12 t value)
    (by
        simp only [observeAt, p12, Bind.bind, Option.bind, offsetAt c.base 12 (by decide)]
        rw [x10_12]
        try rfl)
  change ProtectedFrame c.footprint c.entry s16 at f16
  change s16.regs.get? .PC = some (atSite c.base 16) at p16
  have x12_16 : s16.regs.get? .x12 = some (portWord c) := by
    dsimp only [s12, s16]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg,
      clearedReg, e.input, e.output, e.ra]
  obtain ⟨t16, f20, p20⟩ := registerTrace (instr := .SHIFTIOP (8, r 12, r 13, .SRLI)) (off := 16) (width := 4)
    (reg := .x13) (value := (portWord c >>> (8 : Nat))) e f16 p16 (by decide)
    (by refine .full _ (by decide) ?_
        rw [wordAt c.mapping c.base 16 (by decide),
          show BitVec.append (halfword 18) (halfword 16) = 0x00865693#32 by decide]
        exact decode16 _ (noLanding e f16))
    (by simp [ScratchRegister]) (by decide)
    (srli8 _ _ (read12 _ _ (stageRead x12_16 (by decide))))
    (ev := pureEvent c 16) (by
        simp only [observeAt, p16, Bind.bind, Option.bind, offsetAt c.base 16 (by decide)]
        try rfl)
  change ProtectedFrame c.footprint c.entry s20 at f20
  change s20.regs.get? .PC = some (atSite c.base 20) at p20
  have x12_20 : s20.regs.get? .x12 = some (portWord c) := by
    dsimp only [s12, s16, s20]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg,
      clearedReg, e.input, e.output, e.ra]
  obtain ⟨t20, f24, p24⟩ := registerTrace (instr := .ITYPE (255, r 12, r 14, .ANDI)) (off := 20) (width := 4)
    (reg := .x14) (value := (portWord c &&& 255#64)) e f20 p20 (by decide)
    (by refine .full _ (by decide) ?_
        rw [wordAt c.mapping c.base 20 (by decide),
          show BitVec.append (halfword 22) (halfword 20) = 0x0ff67713#32 by decide]
        exact decode20 _ (noLanding e f20))
    (by simp [ScratchRegister]) (by decide)
    (mask12 _ _ (read12 _ _ (stageRead x12_20 (by decide))))
    (ev := pureEvent c 20) (by
        simp only [observeAt, p20, Bind.bind, Option.bind, offsetAt c.base 20 (by decide)]
        try rfl)
  change ProtectedFrame c.footprint c.entry s24 at f24
  change s24.regs.get? .PC = some (atSite c.base 24) at p24
  have x14_24 : s24.regs.get? .x14 = some (portWord c &&& 255#64) := by
    dsimp only [s12, s16, s20, s24]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg,
      clearedReg, e.input, e.output, e.ra]
  obtain ⟨t24, f26, p26⟩ := registerTrace (instr := .C_SLLI (8, r 14)) (off := 24) (width := 2)
    (reg := .x14) (value := ((portWord c &&& 255#64) <<< (8 : Nat))) e f24 p24 (by decide)
    (.compressed _ (by decide) (decode24 _ (zca_of_frame f24 e.misa)))
    (by simp [ScratchRegister]) (by decide)
    (slli8 _ _ (read14 _ _ (stageRead x14_24 (by decide))))
    (ev := pureEvent c 24) (by
        simp only [observeAt, p24, Bind.bind, Option.bind, offsetAt c.base 24 (by decide)]
        try rfl)
  change ProtectedFrame c.footprint c.entry s26 at f26
  change s26.regs.get? .PC = some (atSite c.base 26) at p26
  have x13_26 : s26.regs.get? .x13 = some (portWord c >>> (8 : Nat)) := by
    dsimp only [s12, s16, s20, s24, s26]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg,
      clearedReg, e.input, e.output, e.ra]
  have x14_26 : s26.regs.get? .x14 = some ((portWord c &&& 255#64) <<< (8 : Nat)) := by
    dsimp only [s12, s16, s20, s24, s26]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg,
      clearedReg, e.input, e.output, e.ra]
  obtain ⟨t26, f30, p30⟩ := registerTrace (instr := .RTYPE (r 14, r 13, r 12, .OR)) (off := 26) (width := 4)
    (reg := .x12) (value := (portValue c)) e f26 p26 (by decide)
    (by refine .full _ (by decide) ?_
        rw [wordAt c.mapping c.base 26 (by decide),
          show BitVec.append (halfword 28) (halfword 26) = 0x00e6e633#32 by decide]
        exact decode26 _ (noLanding e f26))
    (by simp [ScratchRegister]) (by decide)
    (mergePort _ _ _ (read13 _ _ (stageRead x13_26 (by decide))) (read14 _ _ (stageRead x14_26 (by decide))))
    (ev := pureEvent c 26) (by
        simp only [observeAt, p26, Bind.bind, Option.bind, offsetAt c.base 26 (by decide)]
        try rfl)
  change ProtectedFrame c.footprint c.entry s30 at f30
  change s30.regs.get? .PC = some (atSite c.base 30) at p30
  have x11_30 : s30.regs.get? .x11 = some c.buffers.output := by
    dsimp only [s12, s16, s20, s24, s26, s30]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg,
      clearedReg, e.input, e.output, e.ra]
  have x12_30 : s30.regs.get? .x12 = some (portValue c) := by
    dsimp only [s12, s16, s20, s24, s26, s30]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg,
      clearedReg, e.input, e.output, e.ra]
  obtain ⟨t30, f32, p32⟩ := outputTrace (instr := .C_SD (1, .Cregidx 3, .Cregidx 4)) (src := r 12)
    (imm := 8) (n := 8) (outputOff := 8) e f30 p30 x11_30 (by decide)
    (.compressed _ (by decide) (decode30 _ (zca_of_frame f30 e.misa)))
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (read12 _ _ (stageRead x12_30 (by decide)))
    (by
        simp only [observeAt, p30, Bind.bind, Option.bind, offsetAt c.base 30 (by decide)]
        rw [x11_30]
        try rfl)
  change ProtectedFrame c.footprint c.entry s32 at f32
  change s32.regs.get? .PC = some (atSite c.base 32) at p32
  have x10_32 : s32.regs.get? .x10 = some c.buffers.input := by
    dsimp only [s12, s16, s20, s24, s26, s30, s32]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg,
      clearedReg, e.input, e.output, e.ra]
  obtain ⟨t32, f36, p36⟩ := loadTrace (instr := .LOAD (0, r 10, r 13, true, 2)) (dst := .x13)
    (dstReg := r 13) (imm := 0) (unsigned := true) (n := 2) (inputOff := 0)
    e f32 p32 x10_32 (by decide)
    (by refine .full _ (by decide) ?_
        rw [wordAt c.mapping c.base 32 (by decide),
          show BitVec.append (halfword 34) (halfword 32) = 0x00055683#32 by decide]
        exact decode32 _ (noLanding e f32))
    (by simp) (by decide) (by decide) rfl rfl (by simp [ScratchRegister]) (by decide)
    rfl (fun value t => write13 t value)
    (by
        simp only [observeAt, p32, Bind.bind, Option.bind, offsetAt c.base 32 (by decide)]
        rw [x10_32]
        simp [loadEvent, storeEvent]
        try rfl)
  change ProtectedFrame c.footprint c.entry s36 at f36
  change s36.regs.get? .PC = some (atSite c.base 36) at p36
  obtain ⟨t36, f38, p38⟩ := registerTrace (instr := .C_LI (10, r 14)) (off := 36) (width := 2)
    (reg := .x14) (value := 10#64) e f36 p36 (by decide)
    (.compressed _ (by decide) (decode36 _ (zca_of_frame f36 e.misa)))
    (by simp [ScratchRegister]) (by decide)
    (li14 _ 10)
    (ev := pureEvent c 36) (by
        simp only [observeAt, p36, Bind.bind, Option.bind, offsetAt c.base 36 (by decide)]
        try rfl)
  change ProtectedFrame c.footprint c.entry s38 at f38
  change s38.regs.get? .PC = some (atSite c.base 38) at p38
  have x13_38 : s38.regs.get? .x13 = some (loadValue c 0 2 true) := by
    dsimp only [s12, s16, s20, s24, s26, s30, s32, s36, s38]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg,
      clearedReg, e.input, e.output, e.ra]
  have x14_38 : s38.regs.get? .x14 = some 10#64 := by
    dsimp only [s12, s16, s20, s24, s26, s30, s32, s36, s38]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg,
      clearedReg, e.input, e.output, e.ra]

  have decoded : DecodedAt c s38 38 4 (.BTYPE (18, r 14, r 13, .BEQ)) :=
    (by refine .full _ (by decide) ?_
        rw [wordAt c.mapping c.base 38 (by decide),
          show BitVec.append (halfword 40) (halfword 38) = 0x00e68963#32 by decide]
        exact decode38 _ (noLanding e f38))
  have familyWord : loadValue c 0 2 true = BitVec.ofNat 64 (nativeFamily .linux family) := by
    unfold loadValue
    rw [show (c.buffers.input + BitVec.ofNat 64 0) = c.buffers.input from BitVec.add_zero _,e.familyBytes]
    cases family <;> rfl
  rw [familyWord] at x13_38
  let u := stage c s38 38 4
  have sf := frameStage f38 38 4
  have pc : u.regs.get? .PC = some (atSite c.base 38) := stageRead p38 (by decide)
  have effect := branchEffect e sf pc (read14 u _ (stageRead x14_38 (by decide)))
    (read13 u _ (stageRead x13_38 (by decide)))
  have next : (branchNext c u family).regs.get? .nextPC = some (atSite c.base (branchDst family)) := by
    cases family
    · exact read_put s38 .nextPC _
    · exact read_put u .nextPC _
  have retired := retireAt e f38 p38 (by decide) decoded effect next
  have observed : observeAt c.base s38 = some (pureEvent c 38) := by
    unfold observeAt
    rw [p38]
    simp only [Bind.bind,Option.bind,offsetAt c.base 38 (by decide)]
    rfl
  refine ⟨t12.append (t16.append (t20.append (t24.append (t26.append (t30.append (t32.append (t36.append (.next observed retired (.done _))))))))), ?_, read_put _ .PC _⟩
  have fnext : ProtectedFrame c.footprint c.entry (branchNext c u family) := by
    cases family
    · exact sf
    · exact frame_trans sf (frame_put _ _ _ _ (by simp [ScratchRegister]))
  exact frame_trans fnext (frame_put _ _ _ _ (by simp [ScratchRegister]))

private theorem readyReg (c : Context) (family : Family) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC)
    (r13 : reg ≠ .x13) (r14 : reg ≠ .x14) (r12 : reg ≠ .x12) :
    (dispatch c family).regs.get? reg = c.entry.regs.get? reg := by
  simp only [dispatch, branchStepReg _ _ _ _ pc next,
    registerStepReg _ _ _ _ _ _ _ pc next r13, registerStepReg _ _ _ _ _ _ _ pc next r14,
    registerStepReg _ _ _ _ _ _ _ pc next r12, storeStepReg _ _ _ _ _ _ _ _ pc next,
    clearedReg _ _ pc next]

def finishipv4 (c : Context) : RAMMachine :=
  let s42 := dispatch c .ipv4
  let s44 := registerStep c s42 42 2 .x13 4#64
  let s46 := storeStep c s44 44 2 (c.physicalOutput + 0#64) 8 4#64
  let s50 := registerStep c s46 46 4 .x14 (loadValue c 4 4 true)
  let s52 := storeStep c s50 50 2 (c.physicalOutput + 16#64) 4 (loadValue c 4 4 true)
  let s54 := registerStep c s52 52 2 .x10 0
  let s56 := returned c s54 54
  s56

private theorem fetchedipv4 {c : Context} (e : Entry c .ipv4) :
    Fetched c.base (dispatch c .ipv4)
      [pureEvent c 42, storeEvent c 44 (c.buffers.output + 0#64) 8,
      loadEvent c 46 4 4, storeEvent c 50 (c.buffers.output + 16#64) 4,
      pureEvent c 52, pureEvent c 54] (finishipv4 c) := by
  let s42 := dispatch c .ipv4
  let s44 := registerStep c s42 42 2 .x13 4#64
  let s46 := storeStep c s44 44 2 (c.physicalOutput + 0#64) 8 4#64
  let s50 := registerStep c s46 46 4 .x14 (loadValue c 4 4 true)
  let s52 := storeStep c s50 50 2 (c.physicalOutput + 16#64) 4 (loadValue c 4 4 true)
  let s54 := registerStep c s52 52 2 .x10 0
  let s56 := returned c s54 54
  obtain ⟨_, f42, p42⟩ := fetchedDispatch e
  change ProtectedFrame c.footprint c.entry s42 at f42
  change s42.regs.get? .PC = some (atSite c.base 42) at p42
  obtain ⟨t42, f44, p44⟩ := registerTrace (instr := .C_LI (4, r 13)) (off := 42) (width := 2)
    (reg := .x13) (value := 4#64) e f42 p42 (by decide)
    (.compressed _ (by decide) (decode42 _ (zca_of_frame f42 e.misa)))
    (by simp [ScratchRegister]) (by decide)
    (li13 _ 4)
    (ev := pureEvent c 42) (by
        simp only [observeAt, p42, Bind.bind, Option.bind, offsetAt c.base 42 (by decide)]
        try rfl)
  change ProtectedFrame c.footprint c.entry s44 at f44
  change s44.regs.get? .PC = some (atSite c.base 44) at p44
  have x11_44 : s44.regs.get? .x11 = some c.buffers.output := by
    dsimp only [s42, s44]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg,
      readyReg, e.input, e.output, e.ra]
  have x13_44 : s44.regs.get? .x13 = some 4#64 := by
    dsimp only [s42, s44]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg,
      readyReg, e.input, e.output, e.ra]
  obtain ⟨t44, f46, p46⟩ := outputTrace (instr := .C_SD (0, .Cregidx 3, .Cregidx 5)) (src := r 13)
    (imm := 0) (n := 8) (outputOff := 0) e f44 p44 x11_44 (by decide)
    (.compressed _ (by decide) (decode44 _ (zca_of_frame f44 e.misa)))
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (read13 _ _ (stageRead x13_44 (by decide)))
    (by
        simp only [observeAt, p44, Bind.bind, Option.bind, offsetAt c.base 44 (by decide)]
        rw [x11_44]
        simp [loadEvent, storeEvent]
        try rfl)
  change ProtectedFrame c.footprint c.entry s46 at f46
  change s46.regs.get? .PC = some (atSite c.base 46) at p46
  have x10_46 : s46.regs.get? .x10 = some c.buffers.input := by
    dsimp only [s42, s44, s46]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg,
      readyReg, e.input, e.output, e.ra]
  obtain ⟨t46, f50, p50⟩ := loadTrace (instr := .LOAD (4, r 10, r 14, true, 4)) (dst := .x14)
    (dstReg := r 14) (imm := 4) (unsigned := true) (n := 4) (inputOff := 4)
    e f46 p46 x10_46 (by decide)
    (by refine .full _ (by decide) ?_
        rw [wordAt c.mapping c.base 46 (by decide),
          show BitVec.append (halfword 48) (halfword 46) = 0x00456703#32 by decide]
        exact decode46 _ (noLanding e f46))
    (by decide) (by decide) (by decide) rfl rfl (by simp [ScratchRegister]) (by decide)
    rfl (fun value t => write14 t value)
    (by
        simp only [observeAt, p46, Bind.bind, Option.bind, offsetAt c.base 46 (by decide)]
        rw [x10_46]
        try rfl)
  change ProtectedFrame c.footprint c.entry s50 at f50
  change s50.regs.get? .PC = some (atSite c.base 50) at p50
  have x11_50 : s50.regs.get? .x11 = some c.buffers.output := by
    dsimp only [s42, s44, s46, s50]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg,
      readyReg, e.input, e.output, e.ra]
  have x14_50 : s50.regs.get? .x14 = some (loadValue c 4 4 true) := by
    dsimp only [s42, s44, s46, s50]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg,
      readyReg, e.input, e.output, e.ra]
  obtain ⟨t50, f52, p52⟩ := outputTrace (instr := .C_SW (4, .Cregidx 3, .Cregidx 6)) (src := r 14)
    (imm := 16) (n := 4) (outputOff := 16) e f50 p50 x11_50 (by decide)
    (.compressed _ (by decide) (decode50 _ (zca_of_frame f50 e.misa)))
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (read14 _ _ (stageRead x14_50 (by decide)))
    (by
        simp only [observeAt, p50, Bind.bind, Option.bind, offsetAt c.base 50 (by decide)]
        rw [x11_50]
        try rfl)
  change ProtectedFrame c.footprint c.entry s52 at f52
  change s52.regs.get? .PC = some (atSite c.base 52) at p52
  obtain ⟨t52, f54, p54⟩ := statusTrace e f52 p52 (by decide) (by decide)
    (by
        simp only [observeAt, p52, Bind.bind, Option.bind, offsetAt c.base 52 (by decide)]
        try rfl)
  change ProtectedFrame c.footprint c.entry s54 at f54
  change s54.regs.get? .PC = some (atSite c.base 54) at p54
  have x1_54 : s54.regs.get? .x1 = some c.target := by
    dsimp only [s42, s44, s46, s50, s52, s54]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg,
      readyReg, e.input, e.output, e.ra]
  have t54 := returnTrace e f54 p54 x1_54 (by decide) (by decide)
    (by
        simp only [observeAt, p54, Bind.bind, Option.bind, offsetAt c.base 54 (by decide)]
        try rfl)
  exact t42.append (t44.append (t46.append (t50.append (t52.append (t54)))))

def finishipv6 (c : Context) : RAMMachine :=
  let s56 := dispatch c .ipv6
  let s58 := registerStep c s56 56 2 .x13 6#64
  let s60 := storeStep c s58 58 2 (c.physicalOutput + 0#64) 8 6#64
  let s62 := registerStep c s60 60 2 .x14 (loadValue c 8 8 false)
  let s64 := registerStep c s62 62 2 .x15 (loadValue c 16 8 false)
  let s66 := storeStep c s64 64 2 (c.physicalOutput + 16#64) 8 (loadValue c 8 8 false)
  let s68 := storeStep c s66 66 2 (c.physicalOutput + 24#64) 8 (loadValue c 16 8 false)
  let s70 := registerStep c s68 68 2 .x10 0
  let s72 := returned c s70 70
  s72

private theorem fetchedipv6 {c : Context} (e : Entry c .ipv6) :
    Fetched c.base (dispatch c .ipv6)
      [pureEvent c 56, storeEvent c 58 (c.buffers.output + 0#64) 8,
      loadEvent c 60 8 8, loadEvent c 62 16 8,
      storeEvent c 64 (c.buffers.output + 16#64) 8, storeEvent c 66 (c.buffers.output + 24#64) 8,
      pureEvent c 68, pureEvent c 70] (finishipv6 c) := by
  let s56 := dispatch c .ipv6
  let s58 := registerStep c s56 56 2 .x13 6#64
  let s60 := storeStep c s58 58 2 (c.physicalOutput + 0#64) 8 6#64
  let s62 := registerStep c s60 60 2 .x14 (loadValue c 8 8 false)
  let s64 := registerStep c s62 62 2 .x15 (loadValue c 16 8 false)
  let s66 := storeStep c s64 64 2 (c.physicalOutput + 16#64) 8 (loadValue c 8 8 false)
  let s68 := storeStep c s66 66 2 (c.physicalOutput + 24#64) 8 (loadValue c 16 8 false)
  let s70 := registerStep c s68 68 2 .x10 0
  let s72 := returned c s70 70
  obtain ⟨_, f56, p56⟩ := fetchedDispatch e
  change ProtectedFrame c.footprint c.entry s56 at f56
  change s56.regs.get? .PC = some (atSite c.base 56) at p56
  obtain ⟨t56, f58, p58⟩ := registerTrace (instr := .C_LI (6, r 13)) (off := 56) (width := 2)
    (reg := .x13) (value := 6#64) e f56 p56 (by decide)
    (.compressed _ (by decide) (decode56 _ (zca_of_frame f56 e.misa)))
    (by simp [ScratchRegister]) (by decide)
    (li13 _ 6)
    (ev := pureEvent c 56) (by
        simp only [observeAt, p56, Bind.bind, Option.bind, offsetAt c.base 56 (by decide)]
        try rfl)
  change ProtectedFrame c.footprint c.entry s58 at f58
  change s58.regs.get? .PC = some (atSite c.base 58) at p58
  have x11_58 : s58.regs.get? .x11 = some c.buffers.output := by
    dsimp only [s56, s58]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg,
      readyReg, e.input, e.output, e.ra]
  have x13_58 : s58.regs.get? .x13 = some 6#64 := by
    dsimp only [s56, s58]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg,
      readyReg, e.input, e.output, e.ra]
  obtain ⟨t58, f60, p60⟩ := outputTrace (instr := .C_SD (0, .Cregidx 3, .Cregidx 5)) (src := r 13)
    (imm := 0) (n := 8) (outputOff := 0) e f58 p58 x11_58 (by decide)
    (.compressed _ (by decide) (decode58 _ (zca_of_frame f58 e.misa)))
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (read13 _ _ (stageRead x13_58 (by decide)))
    (by
        simp only [observeAt, p58, Bind.bind, Option.bind, offsetAt c.base 58 (by decide)]
        rw [x11_58]
        simp [loadEvent, storeEvent]
        try rfl)
  change ProtectedFrame c.footprint c.entry s60 at f60
  change s60.regs.get? .PC = some (atSite c.base 60) at p60
  have x10_60 : s60.regs.get? .x10 = some c.buffers.input := by
    dsimp only [s56, s58, s60]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg,
      readyReg, e.input, e.output, e.ra]
  obtain ⟨t60, f62, p62⟩ := loadTrace (instr := .C_LD (1, .Cregidx 2, .Cregidx 6)) (dst := .x14)
    (dstReg := r 14) (imm := 8) (unsigned := false) (n := 8) (inputOff := 8)
    e f60 p60 x10_60 (by decide)
    (.compressed _ (by decide) (decode60 _ (zca_of_frame f60 e.misa)))
    (by decide) (by decide) (by decide) rfl rfl (by simp [ScratchRegister]) (by decide)
    rfl (fun value t => write14 t value)
    (by
        simp only [observeAt, p60, Bind.bind, Option.bind, offsetAt c.base 60 (by decide)]
        rw [x10_60]
        try rfl)
  change ProtectedFrame c.footprint c.entry s62 at f62
  change s62.regs.get? .PC = some (atSite c.base 62) at p62
  have x10_62 : s62.regs.get? .x10 = some c.buffers.input := by
    dsimp only [s56, s58, s60, s62]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg,
      readyReg, e.input, e.output, e.ra]
  obtain ⟨t62, f64, p64⟩ := loadTrace (instr := .C_LD (2, .Cregidx 2, .Cregidx 7)) (dst := .x15)
    (dstReg := r 15) (imm := 16) (unsigned := false) (n := 8) (inputOff := 16)
    e f62 p62 x10_62 (by decide)
    (.compressed _ (by decide) (decode62 _ (zca_of_frame f62 e.misa)))
    (by decide) (by decide) (by decide) rfl rfl (by simp [ScratchRegister]) (by decide)
    rfl (fun value t => write15 t value)
    (by
        simp only [observeAt, p62, Bind.bind, Option.bind, offsetAt c.base 62 (by decide)]
        rw [x10_62]
        try rfl)
  change ProtectedFrame c.footprint c.entry s64 at f64
  change s64.regs.get? .PC = some (atSite c.base 64) at p64
  have x11_64 : s64.regs.get? .x11 = some c.buffers.output := by
    dsimp only [s56, s58, s60, s62, s64]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg,
      readyReg, e.input, e.output, e.ra]
  have x14_64 : s64.regs.get? .x14 = some (loadValue c 8 8 false) := by
    dsimp only [s56, s58, s60, s62, s64]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg,
      readyReg, e.input, e.output, e.ra]
  obtain ⟨t64, f66, p66⟩ := outputTrace (instr := .C_SD (2, .Cregidx 3, .Cregidx 6)) (src := r 14)
    (imm := 16) (n := 8) (outputOff := 16) e f64 p64 x11_64 (by decide)
    (.compressed _ (by decide) (decode64 _ (zca_of_frame f64 e.misa)))
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (read14 _ _ (stageRead x14_64 (by decide)))
    (by
        simp only [observeAt, p64, Bind.bind, Option.bind, offsetAt c.base 64 (by decide)]
        rw [x11_64]
        try rfl)
  change ProtectedFrame c.footprint c.entry s66 at f66
  change s66.regs.get? .PC = some (atSite c.base 66) at p66
  have x11_66 : s66.regs.get? .x11 = some c.buffers.output := by
    dsimp only [s56, s58, s60, s62, s64, s66]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg,
      readyReg, e.input, e.output, e.ra]
  have x15_66 : s66.regs.get? .x15 = some (loadValue c 16 8 false) := by
    dsimp only [s56, s58, s60, s62, s64, s66]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg,
      readyReg, e.input, e.output, e.ra]
  obtain ⟨t66, f68, p68⟩ := outputTrace (instr := .C_SD (3, .Cregidx 3, .Cregidx 7)) (src := r 15)
    (imm := 24) (n := 8) (outputOff := 24) e f66 p66 x11_66 (by decide)
    (.compressed _ (by decide) (decode66 _ (zca_of_frame f66 e.misa)))
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (read15 _ _ (stageRead x15_66 (by decide)))
    (by
        simp only [observeAt, p66, Bind.bind, Option.bind, offsetAt c.base 66 (by decide)]
        rw [x11_66]
        try rfl)
  change ProtectedFrame c.footprint c.entry s68 at f68
  change s68.regs.get? .PC = some (atSite c.base 68) at p68
  obtain ⟨t68, f70, p70⟩ := statusTrace e f68 p68 (by decide) (by decide)
    (by
        simp only [observeAt, p68, Bind.bind, Option.bind, offsetAt c.base 68 (by decide)]
        try rfl)
  change ProtectedFrame c.footprint c.entry s70 at f70
  change s70.regs.get? .PC = some (atSite c.base 70) at p70
  have x1_70 : s70.regs.get? .x1 = some c.target := by
    dsimp only [s56, s58, s60, s62, s64, s66, s68, s70]
    simp (disch := decide) only [registerStepReg, registerStepValue, storeStepReg,
      readyReg, e.input, e.output, e.ra]
  have t70 := returnTrace e f70 p70 x1_70 (by decide) (by decide)
    (by
        simp only [observeAt, p70, Bind.bind, Option.bind, offsetAt c.base 70 (by decide)]
        try rfl)
  exact t56.append (t58.append (t60.append (t62.append (t64.append (t66.append (t68.append (t70)))))))

theorem normalResult (c : Context) (family : Family) :
    NormalReturn c (match family with | .ipv4 => finishipv4 c | .ipv6 => finishipv6 c) := by
  cases family
  all_goals
    refine ⟨read_put _ .PC _, ?_, ?_⟩
    · simp (disch := decide) only [finishipv4, finishipv6, returnedReg, registerStepValue, status]
    · intro reg pc next s10 s13 s14 s15 s12
      simp only [finishipv4, finishipv6, returnedReg _ _ _ _ pc next,
        registerStepReg _ _ _ _ _ _ _ pc next s10, registerStepReg _ _ _ _ _ _ _ pc next s13,
        registerStepReg _ _ _ _ _ _ _ pc next s14,
        registerStepReg _ _ _ _ _ _ _ pc next s15, storeStepReg _ _ _ _ _ _ _ _ pc next,
        readyReg _ _ _ pc next s13 s14 s12]

theorem fetchedResult {c : Context} {family : Family} (e : Entry c family) :
    Fetched c.base c.entry (expectedTrace c family)
      (match family with | .ipv4 => finishipv4 c | .ipv6 => finishipv6 c) := by
  obtain ⟨clear, _, _, _⟩ := fetched_clear e
  obtain ⟨branch, _, _⟩ := fetchedDispatch e
  cases family
  · simpa only [expectedTrace, clearEvent, atSite, loadEvent, pureEvent, storeEvent,
      BitVec.add_zero, List.append_nil, List.cons_append] using
      (clear.append (branch.append (fetchedipv4 e)))
  · simpa only [expectedTrace, clearEvent, atSite, loadEvent, pureEvent, storeEvent,
      BitVec.add_zero, List.append_nil, List.cons_append] using
      (clear.append (branch.append (fetchedipv6 e)))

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
    ((loadValue c offset n unsigned).extractLsb' 0 (8 * n)).extractLsb' (8 * i) 8 =
      c.mapping.byteAt (c.buffers.input + BitVec.ofNat 64 (offset + i)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit h
  have lim : 8 * i + bit < 8 * n := by omega
  have lim64 : 8 * i + bit < 64 := by rcases width with rfl | rfl <;> omega
  have eq := packedBit c.mapping (c.buffers.input + BitVec.ofNat 64 offset) n i bit inside h
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  unfold loadValue extend_value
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


def clearMemory (c : Context) : RAMMachine :=
  let s := patch c.entry (c.physicalOutput + 8#64) (n := 8) 0
  let s := patch s (c.physicalOutput + 16#64) (n := 8) 0
  patch s (c.physicalOutput + 24#64) (n := 8) 0

def outputMemory (c : Context) (family : Family) : RAMMachine :=
  let s := patch (clearMemory c) (c.physicalOutput + 8#64) (n := 8)
    ((portValue c).extractLsb' 0 64)
  match family with
  | .ipv4 =>
    let s := patch s (c.physicalOutput + 0#64) (n := 8) (4#64)
    patch s (c.physicalOutput + 16#64) (n := 4) ((loadValue c 4 4 true).extractLsb' 0 32)
  | .ipv6 =>
    let s := patch s (c.physicalOutput + 0#64) (n := 8) (6#64)
    let s := patch s (c.physicalOutput + 16#64) (n := 8) ((loadValue c 8 8 false).extractLsb' 0 64)
    patch s (c.physicalOutput + 24#64) (n := 8) ((loadValue c 16 8 false).extractLsb' 0 64)

set_option maxHeartbeats 2000000 in
theorem resultMemEq (c : Context) (family : Family) :
    (match family with | .ipv4 => finishipv4 c | .ipv6 => finishipv6 c).mem =
      (outputMemory c family).mem := by
  cases family <;> rfl

set_option maxHeartbeats 2500000 in
private theorem swap (high low : BitVec 8) :
    let p := (low ++ high).zeroExtend 64
    ((p >>> (8 : Nat)) ||| ((p &&& 255#64) <<< (8 : Nat))) =
      (high ++ low).zeroExtend 64 := by
  dsimp only
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have range : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases range with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [BitVec.zeroExtend, BitVec.getElem_append, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  all_goals change (low ++ high)[_] = (high ++ low)[_]
  all_goals rw [BitVec.getElem_append, BitVec.getElem_append] <;> simp

theorem portResult (c : Context) : portValue c =
    (c.mapping.byteAt (c.buffers.input+2) ++ c.mapping.byteAt (c.buffers.input+3)).zeroExtend 64 := by
  have pair : mappedBytes c.mapping (c.buffers.input+2) 2 =
      c.mapping.byteAt (c.buffers.input+3) ++ c.mapping.byteAt (c.buffers.input+2) := by
    simp [mappedBytes, BitVec.add_assoc, show ((2 : Address) + 1) = 3 from rfl]
  unfold portValue portWord loadValue
  rw [show BitVec.ofNat 64 2 = (2 : Address) from rfl, pair]
  exact swap _ _

end Quic.ShellAddress.RISCV64
