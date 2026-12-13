import Proofs.QuicDerWrapRISCV64Header

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerWrap.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

theorem addrStep (p : Address) (i : Nat) : address (p+1) i = address p (i+1) := by
  simp [address, atOffset, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64]

theorem patchSpan_mem {s : Guest} {m t : RAMMachine} (h : m.mem = t.mem)
    (p : Address) (xs : List UInt8) : (patchSpan s m p xs).mem = (patchSpan s t p xs).mem := by
  induction xs generalizing m t p with
  | nil => exact h
  | cons x xs ih =>
    simp only [patchSpan]
    apply ih
    simp [patchRAM,h]

theorem patchSpan_last (s : Guest) (m : RAMMachine) (p : Address) (xs : List UInt8) (b : UInt8) :
    patchRAM (patchSpan s m p xs) (s.physicalAt (address p xs.length)) b.toBitVec =
      patchSpan s m p (xs ++ [b]) := by
  induction xs generalizing m p with
  | nil => simp [patchSpan, addrZero]
  | cons x xs ih =>
    simp only [patchSpan,List.cons_append,List.length_cons]
    rw [← addrStep]
    apply ih

theorem headerLeading (tag : UInt8) (n : Nat) :
    leading tag n ++ [UInt8.ofNat n] = header tag n := by
  by_cases sh : n < 128 <;> by_cases md : n < 256 <;> simp [leading,header,lengthOctets,sh,md]

theorem leadingLength (tag : UInt8) (n : Nat) : (leading tag n).length = headerSize n - 1 := by
  by_cases sh : n < 128 <;> by_cases md : n < 256 <;> simp [leading,headerSize,sh,md]

def headerBytes (k : Public) (s : Guest) :=
  header (UInt8.ofBitVec (liveByte s s.machine k.args)) k.count

def encodedHeader (k : Public) (s : Guest) : RAMMachine :=
  patchSpan s s.machine (output k) (headerBytes k s)

def initialMemory (k : Public) (s : Guest) : RAMMachine :=
  patchWord (encodedHeader k s) (s.physicalAt k.written) (BitVec.ofNat 64 (size k))

def publicationTrace (k : Public) : List Access :=
  writeAt k.entry 68 (address (output k) (headerSize k.count - 1)) 1 ::
  events k.entry [72,74,78] ++ [writeAt k.entry 80 k.written 8,event k.entry 84]

theorem publishHeader {l s} (h : Loaded l s) {t : RAMMachine} (st : Prepared l s t) :
    ∃ u, Executes (publicationTrace (key l s)) t u ∧ CopyState l s u 0 ∧
      u.mem = (initialMemory (key l s) s).mem := by
  let k := key l s
  let b := l.actualEntry
  let d := output k
  let n := k.count
  let len := headerSize n
  let cnt := BitVec.ofNat 64 n
  let off := len-1
  let low := (UInt8.ofNat n).toBitVec
  let total := BitVec.ofNat 64 (size k)
  have countBound : n < 65536 := h.geometry.countBound
  have pos : 0 < len := headerSize_pos n
  have inside : off < size k := by change len-1 < len+n; omega
  have zero : sign_extend (m := 64) (0#12) = 0#64 := by decide
  let a := byteStore s t (address d off) low (address b 72)
  have e68 : Executes [writeAt b 68 (address d off) 1] t a := by
    have byte : cnt.truncate 8 = low := lowOfNat n
    simpa only [byte] using stepStoreByte h StoreAt.lowLength inside st.frame.1 st.pc (address d off)
      cnt st.destination (runX14 st.count) (by simp [zero,d,off,len,n,k])
  have fa := st.frame.storeByte h _ (outputWritable h off inside) low (address b 72)
  have aDst : a.regs.get? .x12 = some (address d off) := by
    simp [a,byteStore_regs,setPCs,read_put_other,st.destination,k,d,n,len,off]
  let c := advance a .x12 (address d len) (address b 74)
  have e72 : Executes [event b 72] a c := by
    have exe := stepAdd h AddAt.stepLow rfl fa.1 (atSetPCs _ _) (address d off) (runX12 aDst _)
    change Executes [event b 72] a (advance a .x12 (address d off + 1#64) (address b 74)) at exe
    rw [addOne,show off+1=len by omega] at exe
    exact exe
  have fc := fa.advance .x12 (address d len) (address b 74) (by simp [ScratchRegister])
  have cDst : c.regs.get? .x12 = some (address d len) := by simp [c,advance,read_put,read_put_other]
  have cStart : c.regs.get? .x16 = some d := by
    simp [c,a,advance,byteStore_regs,setPCs,read_put_other,st.initialDestination,k,d]
  let v := advance c .x16 (BitVec.ofNat 64 len) (address b 78)
  have e74 : Executes [event b 74] c v := by
    have value : address d len - d = BitVec.ofNat 64 len := by simp [address, atOffset]; bv_omega
    simpa only [combine,value] using stepRegOp h RegOpAt.length rfl fc.1 (atAdvance _ _ _ _)
      (address d len) d (runX12 cDst) (runX16 cStart)
  have fv := fc.advance .x16 (BitVec.ofNat 64 len) (address b 78) (by simp [ScratchRegister])
  have vCount : v.regs.get? .x14 = some cnt := by
    simp [v,c,a,advance,byteStore_regs,setPCs,read_put_other,st.count,cnt,n,k]
  have vLen : v.regs.get? .x16 = some (BitVec.ofNat 64 len) := by simp [v,advance,read_put,read_put_other]
  let q := advance v .x16 total (address b 80)
  have e78 : Executes [event b 78] v q := by
    have value : BitVec.ofNat 64 len + cnt = total := (BitVec.ofNat_add ..).symm
    simpa only [combine,value] using stepRegOp h RegOpAt.count rfl fv.1 (atAdvance _ _ _ _)
      (BitVec.ofNat 64 len) cnt (runX16 vLen) (runX14 vCount)
  have fq := fv.advance .x16 total (address b 80) (by simp [ScratchRegister])
  have qWritten : q.regs.get? .x13 = some k.written := by
    simp [q,v,c,a,advance,byteStore_regs,setPCs,read_put_other,st.written,k]
  have qTotal : q.regs.get? .x16 = some total := by simp [q,advance,read_put,read_put_other]
  let w := wordStore s q k.written total (address b 84)
  have e80 : Executes [writeAt b 80 k.written 8] q w :=
    stepStoreWord h total fq.1 (atAdvance _ _ _ _) qWritten qTotal
  have fw := fq.storeWord h total (address b 84)
  have wCount : w.regs.get? .x14 = some cnt := by
    simp [w,q,advance,wordStore_regs,setPCs,read_put_other,vCount]
  let u := setPCs w (address b (if n = 0 then 102 else 86))
  have e84 : Executes [event b 84] w u := by
    have exe := stepBranch h BranchAt.empty fw.1 (atSetPCs _ _) cnt 0 (runX14 wCount) (runZero _)
    have zeroCount : cnt = 0#64 ↔ n = 0 := natWordEq n 0 countBound (by decide)
    by_cases hn : n = 0 <;> simpa [u,branchTest,zeroCount,beq_iff_eq,hn] using exe
  refine ⟨u, (((((e68.append e72).append e74).append e78).append e80).append e84), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, fw.pcs _⟩
    · change u.regs.get? .PC = some (address b (if 0=n then 102 else 86))
      have eq : (0=n) = (n=0) := propext eq_comm
      simp only [eq]
      exact atSetPCs w (address b (if n=0 then 102 else 86))
    · simp [u,w,q,v,c,a,advance,wordStore_regs,byteStore_regs,setPCs,read_put_other,st.source,addrZero]
    · simp [u,setPCs,read_put_other,wCount,cnt,n,k]
    · simp [u,w,q,v,c,advance,wordStore_regs,setPCs,read_put,read_put_other,d,len,n,k]
  · have headerData : q.mem = (encodedHeader k s).mem := by
      let tag := UInt8.ofBitVec (liveByte s s.machine k.args)
      change (patchRAM t (s.physicalAt (address d off)) low).mem = _
      change (patchRAM t (s.physicalAt (address d off)) low).mem =
        (patchSpan s s.machine d (header tag n)).mem
      rw [← headerLeading tag n, ← patchSpan_last, leadingLength]
      simp [patchRAM,st.mem,k,d,n,len,off,low,tag]
    exact patchWord_mem_congr headerData _ _

end Quic.DerWrap.RISCV64
