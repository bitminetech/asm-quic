import Proofs.QuicOnStreamFrameClip
import Proofs.QuicOnStreamFrameRISCV64Decision

noncomputable section
namespace Quic.OnStreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

structure Clipped (a : Invocation) (s : RAMMachine) (off : Nat) : Prop where
  base : Epilogue a (bytes a s) s
  pc : s.regs.get? .PC = some (address (buffers a).entry off)
  state : HasWord s 9 a.b.state
  output : HasWord s 20 a.b.output
  inputAddr : HasWord s 18 a.b.request
  payload : HasWord s 19 a.b.data
  offset : HasWord s 21 (first a.input)
  stop : HasWord s 22 (Registered.stop a.input)
  slot : HasWord s 23 (selected a.input)
  ptr : HasWord s 24 (pointer a.input)
  current : HasWord s 5 (cursor a.input)

def afterClip (a : Invocation) :=
  if a.input.size.stop ≤ Registered.start a.input then 180 else 138

def clipLog (p : Buffers) (loc : Address) (moved : Bool) : List Event :=
  [⟨p.entry + 124,4,[(.read,loc,8)]⟩,⟨p.entry + 128,4,[]⟩] ++
  (if moved then [] else [⟨p.entry + 132,4,[]⟩]) ++ [⟨p.entry + 134,4,[]⟩]

theorem clip (e : Loaded load a) (k : Assessed a s 124)
    (nz : (resolved a.input).offset ≠ 0) (small : a.input.size.stop < StreamRead.streamLimit)
    (ok : creditError a.input = 0#64) (h : CheckedLimits a.input (bytes a s)) :
    ∃ t, Runs a (clipLog a.b (location a.input 312) (decide (a.input.size.offset < Registered.start a.input))) s t ∧
      Clipped a t (afterClip a) ∧ bytes a t = bytes a s := by
  have c := k.base
  have f := field a.input e.geometry nz 312 (by decide) (by decide)
  have read := doneRead a.input f h ok
  have p := c.atPC e k.pc
  have see : reg s .x24 = pointer a.input := by
    have hr : s.regs.get? .x24 = some (pointer a.input) := k.ptr
    simp [reg,hr]
  obtain ⟨r43,p44⟩ := one_load8 e p (by decide) (src := 24) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ k.ptr 312 rfl (location a.input 312) rfl
    ⟨by decide,f.aligned,(.inr (.inl f.scope))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [mappedWord (a := a) (s := s) f.fit rfl,read] at r43 p44
  let u := regStep load.actualEntry 124 s 5 (doneWord a.input)
  change At (a := a) load u 128 at p44
  have done : HasWord u 5 (doneWord a.input) := word_set (validReg _ (by decide)) _
  have off : HasWord u 21 (first a.input) := k.offset.regKeep (by decide)
  have br := one_bltu e p44 (by decide) (lhs := 21) (rhs := 5) (target := 134)
    6 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    off done rfl (pc_relative _ _ rfl) (by decide)
  dsimp only at br
  rw [firstNat,doneNat] at br
  have pre : ∃ z, Runs a ([⟨a.b.entry + 124,4,[(.read,location a.input 312,8)]⟩,
        ⟨a.b.entry + 128,4,[]⟩] ++ (if decide (a.input.size.offset < start a.input)
        then [] else [⟨a.b.entry+132,4,[]⟩])) s z ∧ Clipped a z 134 ∧ bytes a z = bytes a s := by
    by_cases hit : a.input.size.offset < delivered a.input
    · simp only [decide_eq_true hit,if_true] at br
      let v := jumpStep load.actualEntry 128 u (address load.actualEntry 134)
      have pv : At (a := a) load v 134 := br.2
      have cur : HasWord v 5 (cursor a.input) := by
        rw [cursorOfGE _ (by omega)]
        exact jump_keeps done (by decide) (by decide)
      refine ⟨v,?_,⟨⟨c.frame.mem pv.frame rfl,fun _ _ => rfl,c.spill,
        jump_keeps (c.sp.regKeep (by decide)) (by decide) (by decide)⟩,?_,
        jump_keeps (k.state.regKeep (by decide)) (by decide) (by decide),
        jump_keeps (k.output.regKeep (by decide)) (by decide) (by decide),
        jump_keeps (k.inputAddr.regKeep (by decide)) (by decide) (by decide),
        jump_keeps (k.payload.regKeep (by decide)) (by decide) (by decide),
        jump_keeps (k.offset.regKeep (by decide)) (by decide) (by decide),
        jump_keeps (k.stop.regKeep (by decide)) (by decide) (by decide),
        jump_keeps (k.slot.regKeep (by decide)) (by decide) (by decide),
        jump_keeps (k.ptr.regKeep (by decide)) (by decide) (by decide),cur⟩,rfl⟩
      · have path := r43.append br.1
        have lt : a.input.size.offset < start a.input := by unfold start; omega
        simp only [observe,e.width,List.cons_append,List.nil_append,see] at path
        rw [if_pos (decide_eq_true lt),List.append_nil]
        change Runs a ([⟨(buffers a).entry+124,4,[(.read,location a.input 312,8)]⟩,
          ⟨(buffers a).entry+128,4,[]⟩]) s v
        rw [e.entry]
        exact path
      · rw [e.entry]; exact pv.pc
    · simp only [decide_eq_false hit,Bool.false_eq_true,if_false] at br
      let w := skipStep load.actualEntry 128 u
      have pw : At (a := a) load w 132 := br.2
      have rhs : HasWord w 21 (first a.input) := skip_keeps off (by decide) (by decide)
      obtain ⟨r45,pv⟩ := one_add e pw (by decide) (lhs := 0) (rhs := 21) (dst := 5)
        (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
        (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs rfl
      rw [show (0 : Address) + first a.input = first a.input from BitVec.zero_add _] at r45 pv
      let v := regStep load.actualEntry 132 w 5 (first a.input)
      change At (a := a) load v 134 at pv
      have cur : HasWord v 5 (cursor a.input) := by
        rw [cursorOfLE _ (by omega)]
        exact word_set (validReg _ (by decide)) _
      refine ⟨v,?_,⟨⟨c.frame.mem pv.frame rfl,fun _ _ => rfl,c.spill,
        (skip_keeps (c.sp.regKeep (by decide)) (by decide) (by decide)).regKeep (by decide)⟩,?_,
        (skip_keeps (k.state.regKeep (by decide)) (by decide) (by decide)).regKeep (by decide),
        (skip_keeps (k.output.regKeep (by decide)) (by decide) (by decide)).regKeep (by decide),
        (skip_keeps (k.inputAddr.regKeep (by decide)) (by decide) (by decide)).regKeep (by decide),
        (skip_keeps (k.payload.regKeep (by decide)) (by decide) (by decide)).regKeep (by decide),
        (skip_keeps (k.offset.regKeep (by decide)) (by decide) (by decide)).regKeep (by decide),
        (skip_keeps (k.stop.regKeep (by decide)) (by decide) (by decide)).regKeep (by decide),
        (skip_keeps (k.slot.regKeep (by decide)) (by decide) (by decide)).regKeep (by decide),
        (skip_keeps (k.ptr.regKeep (by decide)) (by decide) (by decide)).regKeep (by decide),cur⟩,rfl⟩
      · have path := r43.append (br.1.append r45)
        have lt : ¬ a.input.size.offset < start a.input := by unfold start; omega
        simp only [observe,e.width,List.cons_append,List.nil_append,see] at path
        rw [if_neg (by simp [lt])]
        change Runs a ([⟨(buffers a).entry+124,4,[(.read,location a.input 312,8)]⟩,
          ⟨(buffers a).entry+128,4,[]⟩,⟨(buffers a).entry+132,4,[]⟩]) s v
        rw [e.entry]
        exact path
      · rw [e.entry]; exact pv.pc
  obtain ⟨z,pre,k,mem⟩ := pre
  have c := k.base
  have cmp := one_branch e (c.atPC e k.pc) (by decide) (lhs := 5) (rhs := 22) (target := 180)
    .ge 46 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    k.current k.stop rfl (pc_relative _ _ rfl) (by decide)
  have bit : Quic.HeapFree.RISCV64.Condition.holds .ge (cursor a.input) (stop a.input) =
      decide (a.input.size.stop ≤ start a.input) := by
    simp only [Quic.HeapFree.RISCV64.Condition.holds,cursorNat,endNat _ small]
  dsimp only at cmp
  rw [bit] at cmp
  by_cases hit : a.input.size.stop ≤ start a.input
  · simp only [decide_eq_true hit,if_true] at cmp
    let t := jumpStep load.actualEntry 134 z (address load.actualEntry 180)
    have pt : At (a := a) load t 180 := cmp.2
    refine ⟨t,?_,⟨⟨c.frame.mem pt.frame rfl,fun _ _ => rfl,c.spill,
        jump_keeps c.sp (by decide) (by decide)⟩,?_,
        jump_keeps k.state (by decide) (by decide),
        jump_keeps k.output (by decide) (by decide),
        jump_keeps k.inputAddr (by decide) (by decide),
        jump_keeps k.payload (by decide) (by decide),
        jump_keeps k.offset (by decide) (by decide),
        jump_keeps k.stop (by decide) (by decide),
        jump_keeps k.slot (by decide) (by decide),
        jump_keeps k.ptr (by decide) (by decide),
        jump_keeps k.current (by decide) (by decide)⟩,mem⟩
    · apply pre.append
      have path := cmp.1
      simp only [observe,e.width] at path
      change Runs a [⟨(buffers a).entry+134,4,[]⟩] z t
      rw [e.entry]; exact path
    · rw [e.entry,afterClip,if_pos hit]; exact pt.pc
  · simp only [decide_eq_false hit,Bool.false_eq_true,if_false] at cmp
    let t := skipStep load.actualEntry 134 z
    have pt : At (a := a) load t 138 := cmp.2
    refine ⟨t,?_,⟨⟨c.frame.mem pt.frame rfl,fun _ _ => rfl,c.spill,
        skip_keeps c.sp (by decide) (by decide)⟩,?_,
        skip_keeps k.state (by decide) (by decide),
        skip_keeps k.output (by decide) (by decide),
        skip_keeps k.inputAddr (by decide) (by decide),
        skip_keeps k.payload (by decide) (by decide),
        skip_keeps k.offset (by decide) (by decide),
        skip_keeps k.stop (by decide) (by decide),
        skip_keeps k.slot (by decide) (by decide),
        skip_keeps k.ptr (by decide) (by decide),
        skip_keeps k.current (by decide) (by decide)⟩,mem⟩
    · apply pre.append
      have path := cmp.1
      simp only [observe,e.width] at path
      change Runs a [⟨(buffers a).entry+134,4,[]⟩] z t
      rw [e.entry]; exact path
    · rw [e.entry,afterClip,if_neg hit]; exact pt.pc

end Quic.OnStreamFrame.RISCV64
