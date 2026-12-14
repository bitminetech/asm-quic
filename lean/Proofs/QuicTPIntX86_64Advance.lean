import Expected.QuicTPIntX86_64Advance
import Proofs.QuicTPIntX86_64Bridge
import Proofs.QuicTPIntX86_64Stage

namespace Quic.TPInt.X86_64

open X86

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

theorem combineAddress (base : Val) (i j : Nat) :
    address (address base i) j = address base (i+j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

theorem localAddress (sp : Val) (n i : Nat) :
    address (address sp n) i = address (sp - 8) (8+n+i) := by
  rw [combineAddress]
  unfold address
  rw [Nat.add_assoc, BitVec.ofNat_add]
  bv_omega

private theorem regsStack (stage : Fin 3) (s : Cpu) :
    (bridgeRegs stage s).rsp = s.regs.rsp := by
  simp only [bridgeRegs]
  split <;> rfl

private theorem bridgePreserved (stage : Fin 3) (s : Cpu) :
    (bridgeRegs stage s).r12 = s.regs.r12 ∧ (bridgeRegs stage s).r13 = s.regs.r13 ∧
    (bridgeRegs stage s).r14 = s.regs.r14 ∧ (bridgeRegs stage s).r15 = s.regs.r15 := by
  simp only [bridgeRegs]
  split <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem stage_frame (sp : Val) (prior count : Nat) (room : prior+count ≤ 24) (a : Val)
    (outside : ∀ j < 112, a ≠ address (sp - 8) j) :
    ¬stageScratch sp a ∧ (∀ j < count, a ≠ address (address (sp+32) prior) j) := by
  constructor
  · rintro (⟨j,h,e⟩ | ⟨j,h,e⟩)
    · exact outside j (by omega) e
    · have slot : address (sp+64) j = address (sp - 8) (8+64+j) := localAddress sp 64 j
      exact outside _ (by omega) (e.trans slot)
  · intro j hj e
    rw [combineAddress] at e
    have slot : address (sp+32) (prior+j) = address (sp - 8) (8+32+(prior+j)) :=
      localAddress sp 32 _
    exact outside _ (by omega) (e.trans slot)

theorem stage_advance_equal : StageAdvanceExpected := by
  intro base stage s e pc live clear image wrImage bound
  dsimp only
  intro prior room ptr
  let a := {s with rip := address base (writerSetupOffset stage), regs := bridgeRegs stage s}
  let wire := Quic.Vput.encode (UInt64.ofBitVec a.regs.rsi) bound
  have setup := bridge_equal base stage s pc live image
  have lower : a.regs.rsp = s.regs.rsp := regsStack stage s
  have e' : WriterCallEntry base stage a := by
    refine ⟨rfl,live,image,?_,?_,wrImage,e.writerValid,e.writerCanonical,e.targetCanonical,
      e.resumeCanonical stage,?_,?_,?_,bound,?_⟩ <;> rw [lower]
    · exact e.codeStack
    · exact e.writerStack
    · exact e.noUnderflow
    · exact e.stackValid
    · exact e.aligned
    · exact e.writerOutput
  have dest : a.regs.rdi = address (a.regs.rsp+32) prior := ptr.trans (by rw [lower])
  obtain ⟨initial,ret,start,t,trace,stg,leaf,run,csetup,cpy,events,rip,tlive,df,rsp,rdi,r12,r13,r14,r15,value,frame⟩ :=
    stage_runs base stage a e' prior room dest clear (e.guardCanonical stage)
  rw [lower] at rsp rdi frame
  rw [show a.regs.rdi = address (s.regs.rsp+32) prior from ptr] at value
  have bounded (q : Val) (out : ∀ j < 112, q ≠ address (s.regs.rsp - 8) j) : t.mem.read q = s.mem.read q := by
    obtain ⟨scratch, copy⟩ := stage_frame s.regs.rsp prior wire.length room q out
    rw [← ptr] at copy
    exact frame q scratch copy
  have codeLoaded : memoryImage base t.mem = bytes := by
    rw [← image]
    unfold memoryImage
    apply List.map_congr_left
    intro i hi
    apply congrArg UInt8.ofBitVec
    exact bounded _ (e.codeStack i (List.mem_range.mp hi))
  have writerLoaded :
      Quic.Vput.X86_64.memoryImage (writerBase base) t.mem = Quic.Vput.X86_64.bytes := by
    rw [← wrImage]
    unfold Quic.Vput.X86_64.memoryImage
    apply List.map_congr_left
    intro i hi
    apply congrArg UInt8.ofBitVec
    exact bounded _ (e.writerStack i (List.mem_range.mp hi))
  obtain ⟨x12,x13,x14,x15⟩ := bridgePreserved stage s
  have width : Quic.Vput.widthClass a.regs.rsi = wire.length := by
    unfold wire
    rw [Quic.Vput.encode_loopBytes, Quic.Vput.loopBytes_length]
  have seen := bridge_trace_equal base stage s pc live image
  refine ⟨t,⟨⟨a,trace,seen,rfl,lower,e',width,⟨initial,ret,stg,leaf,run⟩,events,
    ⟨prior,room,ptr,rdi⟩,rsp⟩,a,initial,ret,start,trace,setup,rfl,stg,leaf,run,csetup,cpy⟩,rip,tlive,df,rsp,rdi,
    r12.trans x12,r13.trans x13,r14.trans x14,r15.trans x15,codeLoaded,writerLoaded,value,?_⟩
  intro q scratch out
  exact frame q scratch (by rwa [ptr])

end Quic.TPInt.X86_64
