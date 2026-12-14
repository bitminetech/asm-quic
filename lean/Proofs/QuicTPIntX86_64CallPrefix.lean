import Expected.QuicTPIntX86_64CallPrefix
import Proofs.QuicTPIntX86_64WidthFetch
import Proofs.QuicTPIntX86_64Width
import Proofs.QuicTPIntX86_64LeafFlags

namespace Quic.TPInt.X86_64

open X86

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

private theorem fetchedUnique (base : Val) {s a b : Cpu} (pcs : List Val)
    (one : Fetched base s pcs a) (two : Fetched base s pcs b) : a = b := by
  induction one with
  | done => cases two; rfl
  | @next s a i tail _ found _ ih =>
    cases two with
    | @next _ _ j _ _ other next =>
      rw [found] at other
      have eq : i = j := by cases other; rfl
      subst j
      exact ih next

theorem widthReturnFrame (base : Val) (s : Cpu) (h : (s.mem.readSize .q s.regs.rsi).toNat < 2^62)
    (p : Val) (outside : ∀ j < 160, p ≠ address (stackBase s) j) :
    (widthReturnMem base s h).read p = s.mem.read p := by
  unfold widthReturnMem
  have slot (j : Nat) : address (widthPointer s) j = address (stackBase s) (64+j) := by
    unfold widthPointer address
    simp [BitVec.ofNat_add,BitVec.add_assoc]
  let saved := writeWords s.mem (saves s)
  let call := saved.writeSize .q (stackBase s) (address base 39)
  have noWidth := writeOutside call (widthPointer s) p (entryWidth s h) 8
    (fun j hj => by rw [slot]; exact outside _ (by omega))
  have noCall := writeOutside saved (stackBase s) p (address base 39) 8 (fun j hj => outside j (by omega))
  refine noWidth.trans (noCall.trans ?_)
  apply foldOutside
  intro w hw j hj
  have place (off : Nat) (inside : off+8 ≤ 160) (eq : w.1 = address (stackBase s) off) :
      p ≠ address w.1 j := by
    have shifted : address (address (stackBase s) off) j = address (stackBase s) (off+j) := by
      simp [address,BitVec.ofNat_add,BitVec.add_assoc]
    rw [eq,shifted]
    exact outside _ (by omega)
  simp [saves,preserved,List.zipIdx] at hw
  rcases hw with eq | eq | eq | eq | eq | eq
  · exact place 152 (by decide) (by rw [eq]; unfold stackBase address; bv_omega)
  · exact place 144 (by decide) (by rw [eq]; unfold stackBase address; bv_omega)
  · exact place 136 (by decide) (by rw [eq]; unfold stackBase address; bv_omega)
  · exact place 128 (by decide) (by rw [eq]; unfold stackBase address; bv_omega)
  · exact place 120 (by decide) (by rw [eq]; unfold stackBase address; bv_omega)
  · exact place 112 (by decide) (by rw [eq]; unfold stackBase address; bv_omega)

theorem call_prefix_equal : CallPrefixExpected := by
  intro base s e
  obtain ⟨a,t,pre,leaf,loaded,result,pc,live,sp,_,value,id,cap,out,mem⟩ :=
    through_width_equal base s e.width
  obtain ⟨u,pre',_,_,initialMem,initialSP,input,output,_,_,_,flags⟩ := prefix_equal base s e.width.wrapper
  have aDF : a.flags.df = false := by
    rw [fetchedUnique base _ pre pre']
    exact flags.2.trans e.callerDirection
  have tDF : t.flags.df = false := by
    rw [result]
    exact (leaf_direction_equal.1 _ _ leaf).trans aDF
  have run := width_fetch_equal (widthBase base) a leaf loaded
  rw [← result] at run
  have exactMem : t.mem = widthReturnMem base s e.width.valueBound := mem
  have outside (p : Val) (h : ∀ j < 160, p ≠ address (stackBase s) j) : t.mem.read p = s.mem.read p := by
    rw [exactMem]
    exact widthReturnFrame base s e.width.valueBound p h
  obtain ⟨aa,preA,events⟩ := prefix_trace_equal base s e.width.wrapper
  cases fetchedUnique base _ pre preA
  cases fetchedUnique base _ pre pre'
  have back : a.mem.readSize .q a.regs.rsp = address base 39 := by
    rw [initialMem,initialSP,read_write_word]
  have arg : a.mem.readSize .q a.regs.rdi = s.mem.readSize .q s.regs.rsi := by
    rw [input,initialMem]
    apply Mem.readN_congr
    intro j hj
    change j < 8 at hj
    exact (writeOutside _ _ _ _ 8 (fun k hk => e.width.wrapper.valueStack j hj k (by omega))).trans
      (foldOutside _ _ _ (fun k hk => savesInside s k hk s.regs.rsi 8 e.width.wrapper.valueStack j hj))
  refine ⟨t,⟨⟨a,events,leaf,loaded,input,output,initialSP,back,arg,run⟩,a,_,pre,leaf,run⟩,pc,live,tDF,sp,exactMem,id,value,cap,out,?_,?_,?_,outside⟩
  · rw [← e.width.wrapper.image]
    unfold memoryImage
    apply List.map_congr_left
    intro i hi
    apply congrArg UInt8.ofBitVec
    exact outside _ (e.width.wrapper.codeStack i (List.mem_range.mp hi))
  · rw [← e.writerImage]
    unfold Quic.Vput.X86_64.memoryImage
    apply List.map_congr_left
    intro i hi
    apply congrArg UInt8.ofBitVec
    exact outside _ (e.writerFrame i (List.mem_range.mp hi))
  · rw [exactMem,sp]
    have slot : stackBase s+8+56 = widthPointer s := by unfold widthPointer; bv_omega
    rw [slot]
    exact read_write_word _ _ _

end Quic.TPInt.X86_64
