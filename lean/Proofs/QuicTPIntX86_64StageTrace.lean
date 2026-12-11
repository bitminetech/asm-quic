import Expected.QuicTPIntX86_64StageTrace
import Proofs.QuicTPIntX86_64WriterTrace

namespace Quic.TPInt.X86_64

open X86

theorem bridgeStart_rsp (base : Val) (stage : Fin 3) (s : Cpu) :
    (bridgeStart base stage s).regs.rsp = s.regs.rsp := by
  simp only [bridgeStart,bridgeRegs]
  split <;> rfl

theorem stage_writer_entry (base : Val) (stage : Fin 3) (s : Cpu)
    (e : StageMap base s.regs.rsp) (live : s.ms = none) (image : memoryImage base s.mem = bytes)
    (wr : Quic.Vput.X86_64.memoryImage (writerBase base) s.mem = Quic.Vput.X86_64.bytes)
    (valid : (bridgeRegs stage s).rsi.toNat < 2^62) :
    WriterCallEntry base stage (bridgeStart base stage s) := by
  refine ⟨rfl,live,image,?_,?_,wr,e.writerValid,e.writerCanonical,e.targetCanonical,
    e.resumeCanonical stage,?_,?_,?_,valid,?_⟩ <;> rw [bridgeStart_rsp]
  · exact e.codeStack
  · exact e.writerStack
  · exact e.noUnderflow
  · exact e.stackValid
  · exact e.aligned
  · exact e.writerOutput

theorem stage_trace_equal : StageTraceExpected := by
  constructor
  · intro base stage s t n h
    obtain ⟨u,i,r,c,es,bridge,eq,setup,entry,leaf,copy,loop⟩ := h.execution
    change u = bridgeStart base stage s at eq
    subst u
    refine ⟨es,_,⟨i,r,c,bridge,setup,entry,leaf,copy,loop,rfl⟩,?_⟩
    exact ⟨_,i,r,c,es,bridge,setup,leaf,copy,loop,rfl⟩
  · intro base stage s t a b n preS preT stack width es et ps pt obsS obsT
    obtain ⟨i,r,c,bridge,setup,entry,leaf,copy,loop,pcS⟩ := obsS
    obtain ⟨j,q,d,bridge',setup',entry',leaf',copy',loop',pcT⟩ := obsT
    have leafStack : (bridgeStart base stage s).regs.rsp = (bridgeStart base stage t).regs.rsp := by
      rw [bridgeStart_rsp,bridgeStart_rsp,stack]
    have traces := writer_trace_equal base stage _ _ preS preT leafStack width es et
      ⟨i,r,setup,entry,leaf⟩ ⟨j,q,setup',entry',leaf'⟩
    exact ⟨traces,by rw [pcS,pcT,traces]⟩

end Quic.TPInt.X86_64
