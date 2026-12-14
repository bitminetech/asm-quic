import Proofs.QuicTPIntX86_64WriterTrace
import Proofs.QuicTPIntX86_64CopyTrace
import Expected.QuicTPIntX86_64Finish
import Proofs.QuicTPIntX86_64Capacity
import Proofs.QuicTPIntX86_64Copy
import Proofs.QuicTPIntX86_64Publication
import Proofs.QuicTPIntX86_64Staging
import Proofs.QuicTPIntX86_64Width

namespace Quic.TPInt.X86_64

open X86

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000

theorem finish_equal : FinishExpected := by
  intro base s wire pc live df image canon small cursor code src wireBytes
  let n := wire.length
  let out := s.regs.r15
  let stage := s.regs.rsp+32
  have bound : n < 2^64 := by omega
  have length : stagedLength s = BitVec.ofNat 64 n := by
    unfold stagedLength
    rw [cursor]
    unfold address
    bv_omega
  obtain ⟨q,gate,qPC,qLive,qMem,qFlag,qRegs⟩ := capacity_equal base s pc live image canon
  obtain ⟨g,gate',seenGate⟩ := capacity_trace_equal base s pc live image canon
  cases gate.unique gate'
  have qAddr := congrArg Regs.r15 qRegs
  have qOut : q.regs.r15 = out := qAddr
  have qSource : q.regs.rsi = stage :=
    (congrArg Regs.rsi qRegs)
  have qLen : q.regs.rdx = BitVec.ofNat 64 n := (congrArg Regs.rdx qRegs).trans length
  have qImage : memoryImage base q.mem = bytes := by rw [qMem,image]
  have qsp := congrArg Regs.rsp qRegs
  have qSP : q.regs.rsp = s.regs.rsp := qsp
  have qDf := qFlag.trans df
  have nBits : (stagedLength s).toNat = n := by rw [length,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  rw [nBits] at qPC
  by_cases short : s.regs.r14.toNat < wire.length
  · have isShort : s.regs.r14.toNat < n := short
    rw [if_pos isShort] at qPC
    have run : FinishRun base s q wire.length := ⟨⟨q,seenGate,by simp [short]⟩,q,gate,by simp [short]⟩
    refine ⟨q,run,qPC,qLive,qDf,qImage,qSP,?_⟩
    rw [if_pos short]
    exact ⟨congrArg Regs.rax qRegs,qMem⟩
  · have enough : ¬ s.regs.r14.toNat < n := short
    rw [if_neg enough] at qPC
    let a := {q with
      mem := q.mem.writeSize .q q.regs.r15 q.regs.rdx
      regs := {q.regs with rdi := q.regs.r15+8, rcx := q.regs.rdx}
      rip := address base 296}
    have cover : apart base 318 q.regs.r15 8 := by
      rw [qOut]
      intro i hi j hj
      exact code i hi j (by omega)
    have beginCopy : Fetched base q (publicationPCs base) a :=
      publication_setup_equal base q qPC qLive qImage cover
    have writeImage : memoryImage base a.mem = bytes := by
      rw [← qImage]
      unfold memoryImage
      apply List.map_congr_left
      intro i hi
      apply congrArg UInt8.ofBitVec
      exact writeOutside _ _ _ _ 8 (cover i (List.mem_range.mp hi))
    have aDest : a.regs.rdi = out+8 := congrArg (fun p : Val => p+8) qOut
    have aSrc : a.regs.rsi = stage := qSource
    have aCount : a.regs.rcx = BitVec.ofNat 64 n := qLen
    have outAt (i : Nat) : address a.regs.rdi i = address out (8+i) := by
      rw [aDest]
      exact combineAddress out 8 i
    have dstCode : apart base 318 a.regs.rdi n := by
      intro i hi j hj
      rw [outAt]
      exact code i hi _ (by omega)
    have dstSrc : apart a.regs.rsi n a.regs.rdi n := by
      intro i hi j hj
      rw [aSrc,outAt]
      exact src i hi _ (by omega)
    obtain ⟨b, copied, bPC,bLive,bFlags,bRegs,copyBytes,frame⟩ :=
      byte_copy_equal base 296 n a (by decide) rfl qLive qDf writeImage bound aCount dstCode dstSrc
    have copyImage : memoryImage base b.mem = bytes := by
      rw [← writeImage]
      unfold memoryImage
      apply List.map_congr_left
      intro i hi
      apply congrArg UInt8.ofBitVec
      exact frame _ (dstCode i (List.mem_range.mp hi))
    obtain ⟨t, suffix,tPC,tLive,tDf,tMem,tRegs⟩ := publication_finish_equal base b bPC bLive copyImage
    have head := publication_trace_equal.1 base q qPC qLive qImage cover
    change AddressFetched base q (publicationEvents base q.regs.r15) a at head
    rw [qOut] at head
    have loop := copy_trace_equal base 296 n a (by decide) rfl qLive qDf writeImage bound aCount dstCode b copied
    rw [aDest,aSrc] at loop
    obtain ⟨u,post,seenPost⟩ := publication_trace_equal.2 base b bPC bLive copyImage
    cases suffix.unique post
    have seen : FinishObserved base s t wire.length := by
      refine ⟨q,seenGate,?_⟩
      rw [if_neg short]
      exact ⟨a,b,head,loop,seenPost⟩
    have run : FinishRun base s t wire.length := ⟨seen,q,gate,by
      rw [if_neg short]
      exact ⟨a,b,beginCopy,copied,suffix⟩⟩
    have bsp := congrArg Regs.rsp bRegs
    have tsp := congrArg Regs.rsp tRegs
    have df : t.flags.df = false := tDf.trans ((congrArg Flags.df bFlags).trans qDf)
    refine ⟨t,run,tPC,tLive,df,by rw [tMem,copyImage],tsp.trans (bsp.trans qSP),?_⟩
    rw [if_neg short]
    refine ⟨congrArg Regs.rax tRegs,?_,?_,?_⟩
    · rw [tMem]
      have kept : b.mem.readSize .q out = a.mem.readSize .q out := by
        apply Mem.readN_congr
        intro i hi
        change i < 8 at hi
        apply frame
        intro j hj
        rw [outAt]
        exact address_distinct_offsets _ _ _ (by omega) (by omega) (by omega)
      rw [kept]
      change (q.mem.writeSize .q q.regs.r15 q.regs.rdx).readSize .q out = _
      rw [qOut,read_write_word,qLen]
    · intro i hi
      rw [tMem,← aDest,copyBytes i hi,aSrc]
      change (q.mem.writeSize .q q.regs.r15 q.regs.rdx).read (address stage i) = _
      rw [qOut]
      exact (writeOutside q.mem out (address stage i) q.regs.rdx 8 (fun j hj => src i hi j (by omega))).trans
        ((congrArg (fun m : Mem => m.read (address stage i)) qMem).trans (wireBytes i hi))
    · intro p outside
      rw [tMem,frame _ (fun j hj => by rw [outAt]; exact outside _ (by omega))]
      change (q.mem.writeSize .q q.regs.r15 q.regs.rdx).read p = _
      rw [qOut]
      exact (writeOutside q.mem out p q.regs.rdx 8 (fun j hj => outside j (by omega))).trans
        (congrArg (fun m : Mem => m.read p) qMem)

end Quic.TPInt.X86_64
