import Expected.QuicTPIntX86_64StagingFlow
import Proofs.QuicTPIntX86_64StageTrace
import Expected.QuicTPIntX86_64Staging
import Proofs.QuicTPIntX86_64Advance
import Proofs.QuicTPIntReference

namespace Quic.TPInt.X86_64

open X86

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

theorem address_distinct_offsets (base : Val) (a b : Nat)
    (sa : a < 2^64) (sb : b < 2^64) (difference : a ≠ b) :
    address base a ≠ address base b := by
  intro eq
  have h : BitVec.ofNat 64 a = BitVec.ofNat 64 b := (BitVec.add_right_inj base).mp eq
  have n := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt sa,Nat.mod_eq_of_lt sb] at n
  exact difference n

private theorem scratchSeparate (sp : Val) (i : Nat) (h : i < 32) :
    ¬stageScratch sp (address (sp+32) i) := by
  have a : address (sp+32) i = address (sp - 8) (8+32+i) := localAddress sp 32 i
  rintro (⟨j,hj,e⟩ | ⟨j,hj,e⟩)
  · exact address_distinct_offsets _ _ _ (by omega) (by omega) (by omega) (a.symm.trans e)
  · have b : address (sp+64) j = address (sp - 8) (8+64+j) := localAddress sp 64 j
    exact address_distinct_offsets _ _ _ (by omega) (by omega) (by omega) (a.symm.trans (e.trans b))

private theorem appendBytes (m after : Mem) (sp : Val) (before next : List UInt8)
    (total : before.length+next.length ≤ 24)
    (prior : ∀ i (h : i < before.length), m.read (address (sp+32) i) = before[i].toBitVec)
    (bytes : ∀ i (h : i < next.length),
      after.read (address (address (sp+32) before.length) i) = next[i].toBitVec)
    (frame : ∀ a, ¬stageScratch sp a →
      (∀ i < next.length, a ≠ address (address (sp+32) before.length) i) →
      after.read a = m.read a) :
    ∀ i (h : i < (before++next).length), after.read (address (sp+32) i) = (before++next)[i].toBitVec := by
  intro i hi
  simp only [List.length_append] at hi
  by_cases h : i < before.length
  · have kept := frame (address (sp+32) i) (scratchSeparate sp i (by omega)) (fun j hj => by
      rw [combineAddress]
      exact address_distinct_offsets _ _ _ (by omega) (by omega) (by omega))
    rw [kept,prior i h,List.getElem_append_left h]
  · have within : i-before.length < next.length := by omega
    have pos : before.length + (i-before.length) = i := by omega
    have same := bytes (i-before.length) within
    rw [combineAddress,pos] at same
    rw [same,List.getElem_append_right (by omega)]

private theorem keepWidth (s a : Cpu) (id : List UInt8) (room : id.length ≤ 24)
    (frame : ∀ p, ¬stageScratch s.regs.rsp p → (∀ i < id.length, p ≠ address (s.regs.rsp+32) i) →
      a.mem.read p = s.mem.read p) :
    a.mem.readSize .q (s.regs.rsp+56) = s.mem.readSize .q (s.regs.rsp+56) := by
  let sp := s.regs.rsp
  apply Mem.readN_congr
  intro j hj
  change j < 8 at hj
  change a.mem.read (address (sp+56) j) = s.mem.read (address (sp+56) j)
  apply frame
  · have add : address (sp+56) j = address (sp+32) (24+j) := by
      rw [← combineAddress]
      congr 1
      unfold address
      bv_omega
    rw [add]
    exact scratchSeparate sp _ (by omega)
  · intro i hi
    have left : address (sp+56) j = address (sp - 8) (8+56+j) := localAddress sp 56 j
    have right : address (sp+32) i = address (sp - 8) (8+32+i) := localAddress sp 32 i
    rw [left,right]
    exact address_distinct_offsets _ _ _ (by omega) (by omega) (by omega)

private theorem encodeEq (v w : Val) (h : v = w) (b : v.toNat < 2^62) (c : w.toNat < 2^62) :
    Quic.Vput.encode (UInt64.ofBitVec v) b = Quic.Vput.encode (UInt64.ofBitVec w) c := by
  subst w
  rfl

theorem staging_flow_equal : StagingFlowExpected := by
  intro base s idBound valBound map pc live clear image writer widthSlot
  dsimp only
  let sp := s.regs.rsp
  let id := stagedID s idBound
  let ln := stagedValueLength s valBound
  let val := stagedValue s valBound
  let wire := (id ++ ln) ++ val
  let width := Quic.TPInt.widthWord (UInt64.ofBitVec s.regs.r12) valBound
  have widthValid := Quic.TPInt.widthWord_valid (UInt64.ofBitVec s.regs.r12) valBound
  have ref := Quic.TPInt.reference_equal (UInt64.ofBitVec s.regs.r13) (UInt64.ofBitVec s.regs.r12) 0 idBound valBound
  have room : id.length+ln.length+val.length ≤ 24 := by
    have h : wire.length ≤ 17 := by
      simpa only [wire,id,ln,val,stagedID,stagedValueLength,stagedValue,List.append_assoc] using ref.2.2.2.1
    simp only [wire,List.length_append] at h
    omega
  have idPC : s.rip = address base (beforeWriter 0) := pc
  have idValue : (bridgeRegs 0 s).rsi.toNat < 2^62 := idBound
  have idRoom : 0 + (Quic.Vput.encode (UInt64.ofBitVec (bridgeRegs 0 s).rsi) idValue).length ≤ 24 := by
    change 0+id.length ≤ 24
    omega
  obtain ⟨a,aExec,aPC,aLive,aDF,aSP,aCursor,a12,_,a14,a15,aCode,aWriter,aBytes,aFrame⟩ :=
    stage_advance_equal base 0 s map idPC live clear image writer idValue 0 idRoom (by simp [bridgeRegs,address])
  change a.regs.rsp = sp at aSP
  change a.regs.rdi = address (sp+32) (0+id.length) at aCursor
  have aCur : a.regs.rdi = address (sp+32) id.length := by simpa only [Nat.zero_add] using aCursor
  change (∀ i (h : i < id.length),
    a.mem.read (address (address (sp+32) 0) i) = id[i].toBitVec) at aBytes
  change (∀ p, ¬stageScratch sp p → (∀ i < id.length, p ≠ address (address (sp+32) 0) i) →
    a.mem.read p = s.mem.read p) at aFrame
  have zero : address (sp+32) 0 = sp+32 := by simp [address]
  have idBytes : ∀ i (h : i < id.length), a.mem.read (address (sp+32) i) = id[i].toBitVec := by
    simpa only [zero] using aBytes
  have aWidth : a.mem.readSize .q (a.regs.rsp+56) = width.toBitVec := by
    rw [aSP, keepWidth s a id (by omega) (by simpa only [zero] using aFrame)]
    exact widthSlot
  have lenMap : StageMap base a.regs.rsp := aSP.symm ▸ map
  have lenPC : a.rip = address base (beforeWriter 1) := aPC
  have lenValue : (bridgeRegs 1 a).rsi = width.toBitVec := aWidth
  have lenBound : (bridgeRegs 1 a).rsi.toNat < 2^62 := by rw [lenValue]; exact widthValid
  have encodedLen : Quic.Vput.encode (UInt64.ofBitVec (bridgeRegs 1 a).rsi) lenBound = ln :=
    encodeEq _ _ lenValue lenBound widthValid
  have lenRoom : id.length+(Quic.Vput.encode (UInt64.ofBitVec (bridgeRegs 1 a).rsi) lenBound).length ≤ 24 := by
    rw [encodedLen]
    omega
  have lenDst : (bridgeRegs 1 a).rdi = address (a.regs.rsp+32) id.length := by
    change a.regs.rdi = _
    rw [aSP]
    exact aCur
  obtain ⟨b,bExec,bPC,bLive,bDF,bSP,bCursor,b12,_,b14,b15,bCode,bWriter,bBytes,bFrame⟩ :=
    stage_advance_equal base 1 a lenMap lenPC aLive aDF aCode aWriter lenBound id.length lenRoom lenDst
  rw [encodedLen] at bExec bCursor bBytes bFrame
  rw [aSP] at bCursor bBytes bFrame
  have prefixBytes := appendBytes a.mem b.mem sp id ln (by omega) idBytes bBytes bFrame
  have valMap : StageMap base b.regs.rsp := bSP.symm ▸ lenMap
  have valPC : b.rip = address base (beforeWriter 2) := bPC
  have valEq : (bridgeRegs 2 b).rsi = s.regs.r12 := b12.trans a12
  have valInputBound : (bridgeRegs 2 b).rsi.toNat < 2^62 := by rwa [valEq]
  have encodedVal : Quic.Vput.encode (UInt64.ofBitVec (bridgeRegs 2 b).rsi) valInputBound = val :=
    encodeEq _ _ valEq valInputBound valBound
  have valRoom : (id++ln).length+(Quic.Vput.encode (UInt64.ofBitVec (bridgeRegs 2 b).rsi) valInputBound).length ≤ 24 := by
    rw [encodedVal,List.length_append]
    exact room
  have valDst : (bridgeRegs 2 b).rdi = address (b.regs.rsp+32) (id++ln).length := by
    change b.regs.rdi = _
    rw [bSP,aSP,List.length_append]
    exact bCursor
  obtain ⟨t,tExec,tPC,tLive,tDF,tSP,tCursor,_,_,t14,t15,tCode,_,tBytes,tFrame⟩ :=
    stage_advance_equal base 2 b valMap valPC bLive bDF bCode bWriter valInputBound (id++ln).length valRoom valDst
  rw [encodedVal] at tExec tCursor tBytes tFrame
  rw [bSP,aSP] at tCursor tBytes tFrame
  refine ⟨a,b,t,aExec,bExec,tExec,tPC,tLive,tDF,tCode,tSP.trans (bSP.trans aSP),t14.trans (b14.trans a14),
    t15.trans (b15.trans a15),?_,appendBytes b.mem t.mem sp (id++ln) val
      (by simpa only [List.length_append] using room) prefixBytes tBytes tFrame,?_,?_⟩
  · simpa only [wire,List.length_append] using tCursor
  · intro q outside
    have ⟨s0,c0⟩ := stage_frame sp 0 id.length (by omega) q outside
    have ⟨s1,c1⟩ := stage_frame sp id.length ln.length (by omega) q outside
    have ⟨s2,c2⟩ := stage_frame sp (id++ln).length val.length
      (by simpa only [List.length_append] using room) q outside
    exact (tFrame q s2 c2).trans ((bFrame q s1 c1).trans (aFrame q s0 c0))

  · exact ⟨stage_writer_entry base 0 s map live image writer idValue,
      stage_writer_entry base 1 a lenMap aLive aCode aWriter lenBound,
      stage_writer_entry base 2 b valMap bLive bCode bWriter valInputBound,
      aSP,bSP.trans aSP,lenValue,valEq⟩

theorem staging_equal : StagingExpected := by
  intro base s hi hv map pc live clear image writer width
  obtain ⟨a,b,t,ha,hb,ht,pc',live',df,code,sp,cap,out,cursor,bytes,frame,_⟩ :=
    staging_flow_equal base s hi hv map pc live clear image writer width
  exact ⟨a,b,t,ha,hb,ht,pc',live',df,code,sp,cap,out,cursor,bytes,frame⟩

end Quic.TPInt.X86_64
