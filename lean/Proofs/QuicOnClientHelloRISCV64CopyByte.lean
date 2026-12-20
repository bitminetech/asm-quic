import Proofs.QuicOnClientHelloScratchCopy
import Proofs.QuicOnClientHelloRISCV64CopyAt

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev rr : BitVec 5 → regidx := .Regidx

private theorem decodedReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
open Quic.TPWrite.Registered (ByteWrite)
variable {q : Offers} {mark cur : Address} {payload xs : Wire} {i : Nat}

theorem inst1184 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 1184).run s = .ok (.BTYPE (20,rr 0,rr 5,.BEQ)) s := by
  change (encdec_backwards 0x00028a63).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst1188 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 1188).run s = .ok (.LOAD (0,rr 10,rr 28,true,1)) s := by
  change (encdec_backwards 0x00054e03).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst1192 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 1192).run s = .ok (.STORE (0,rr 28,rr 7,1)) s := by
  change (encdec_backwards 0x01c38023).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst1196 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1196).run s = .ok (.C_ADDI (1,rr 10)) s := by
  change (encdec_compressed_backwards 0x0505).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst1198 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1198).run s = .ok (.C_ADDI (1,rr 7)) s := by
  change (encdec_compressed_backwards 0x0385).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst1200 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1200).run s = .ok (.C_ADDI (-1,rr 5)) s := by
  change (encdec_compressed_backwards 0x12fd).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst1202 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1202).run s = .ok (.C_J (-9)) s := by
  change (encdec_compressed_backwards 0xb7fd).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

namespace Sig

def roundLog (b : Buffers) (cur : Address) (i : Nat) : List Event :=
  [⟨address b.entry 1184,fetchWidth (address b.entry 1184) 1184,[]⟩,
   ⟨address b.entry 1188,fetchWidth (address b.entry 1188) 1188,[(.read,plus cur i,1)]⟩,
   ⟨address b.entry 1192,fetchWidth (address b.entry 1192) 1192,[(.write,plus b.stage i,1)]⟩,
   ⟨address b.entry 1196,fetchWidth (address b.entry 1196) 1196,[]⟩,
   ⟨address b.entry 1198,fetchWidth (address b.entry 1198) 1198,[]⟩,
   ⟨address b.entry 1200,fetchWidth (address b.entry 1200) 1200,[]⟩,
   ⟨address b.entry 1202,fetchWidth (address b.entry 1202) 1202,[]⟩]

theorem roundScope (e : Loaded l a) (hi : i < 4080)
    (read : inside a.b.input (plus cur i) 1) : Scoped .linuxRV a.b (roundLog a.b cur i) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1184)
    (by change 1184 + _ ≤ 1482;have := (fw 1184).2;omega) (fw 1184).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1188)
    (by change 1188 + _ ≤ 1482;have := (fw 1188).2;omega) (fw 1188).1 (singleAccess
      (x := (.read,plus cur i,1)) (show reads .linuxRV a.b (plus cur i) 1 from .inr (.inl read)))) ?_
  refine Scoped.cons (g.observed (d := 1192)
    (by change 1192 + _ ≤ 1482;have := (fw 1192).2;omega) (fw 1192).1 (singleAccess
      (x := (.write,plus a.b.stage i,1))
      (show writes .linuxRV a.b (plus a.b.stage i) 1 from .inr (.inr (.inl (g.stage_byte hi).1))))) ?_
  refine Scoped.cons (g.observed (d := 1196)
    (by change 1196 + _ ≤ 1482;have := (fw 1196).2;omega) (fw 1196).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1198)
    (by change 1198 + _ ≤ 1482;have := (fw 1198).2;omega) (fw 1198).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1200)
    (by change 1200 + _ ≤ 1482;have := (fw 1200).2;omega) (fw 1200).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1202)
    (by change 1202 + _ ≤ 1482;have := (fw 1202).2;omega) (fw 1202).1 noAccess) ?_
  exact .empty

structure CopiedByte (l : Load .linuxRV) (a : Invocation) (s : RAMMachine)
    (cur : Address) (payload xs : Wire) (q : Offers) (mark : Address) (i : Nat) : Prop where
  stage : Staging l a s 1196 cur payload xs q mark (i+1)
  src : HasWord s 10 (plus cur i)
  dst : HasWord s 7 (plus a.b.stage i)
  left : HasWord s 5 (BitVec.ofNat 64 (payload.length - i))
  base : HasWord s 6 a.b.stage

theorem copyByte (e : Loaded l a) (c : Children RAMMachine)
    (h : CopyAt .signature l a s cur payload xs q mark i) (hi : i < payload.length) :
    ∃ t, Route engine .linuxRV a.b c (((roundLog a.b cur i).take 3).map Observation.step) s t ∧
      CopiedByte l a t cur payload xs q mark i := by
  have st := h.stage
  have small := Nat.lt_of_lt_of_le hi st.size
  have f := st.loop.scan.exit
  have idx : i < payload.length := hi
  obtain ⟨read,byte⟩ := st.input.payloadByte idx
  have ok := e.geometry.stage_byte small
  have nz := remainingPositive st.size hi
  have branch := one_branch e f.pc (lhs := 5) (rhs := 0) (target := 1204)
    (by decide +kernel) (inst1184 s (e.controls _ f.pc.frame).2.2) .eq 20 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) h.left rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_neg nz] at branch
  let u := skipStep l.actualEntry 1184 s
  have p1 : At (a := a) l u 1188 := branch.2
  obtain ⟨r1,p2⟩ := one_load1 e p1 (src := 10) (dst := 28)
    (by decide +kernel) (inst1188 u (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.src.skip 0 rfl (plus cur i)
    (by change plus cur i + 0#64 = _;simp) ⟨by decide,Nat.mod_one _,.inr (.inl read)⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have data : mappedBytes (mapping a u) (plus cur i) 1 = payload[i].toBitVec := by
    rw [readByte,show bytes a u = bytes a s from bytes_mem_congr rfl,byte]
  rw [data] at r1 p2
  let v := regStep l.actualEntry 1188 u 28 (payload[i].toBitVec.zeroExtend 64)
  change At (a := a) l v 1192 at p2
  have value : HasWord v 28 (payload[i].toBitVec.zeroExtend 64) := word_set (validReg _ (by decide)) _
  have dst : HasWord v 7 (plus a.b.stage i) := h.dst.skip.regKeep (by decide)
  have ok2 : canWrite a.b (plus a.b.stage i) 1 :=
    ⟨by decide,Nat.mod_one _,.inr (.inr (.inl ok.1))⟩
  obtain ⟨r2,p3⟩ := one_store1 e p2 (base := 7) (src := 28)
    (by decide +kernel) (inst1192 v (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _
    (plus a.b.stage i) dst value 0 rfl (by change plus a.b.stage i + 0#64 = _;simp) ok2 (Nat.mod_one _)
  have trunc : (payload[i].toBitVec.zeroExtend 64).setWidth (8*1) = payload[i].toBitVec := by simp
  rw [trunc] at r2 p3
  let t := storeStep l.actualEntry 1192 v (a.physical (plus a.b.stage i)) 1 payload[i].toBitVec
  change At (a := a) l t 1196 at p3
  have wrote : ByteWrite (bytes a s) (bytes a t) (plus a.b.stage i) payload[i] := by
    rw [show bytes a s = bytes a v from bytes_mem_congr rfl]
    exact storeOctet (s := v) e 1192 ok2 (subvalid e.geometry.staging ok.1) payload[i]
  have events :
      [observe (address l.actualEntry 1184) 1184 s,observe (address l.actualEntry 1188) 1188 u,
       observe (address l.actualEntry 1192) 1192 v] = (roundLog a.b cur i).take 3 := by
    have fromReg : reg u .x10 = plus cur i := reg10 h.src.skip
    have toReg : reg v .x7 = plus a.b.stage i := by
      change v.regs.get? .x7 = some (plus a.b.stage i) at dst
      simp [reg,dst]
    unfold roundLog
    rw [e.located.entry,← fromReg,← toReg];rfl
  have path := branch.1.path.append (r1.path.append r2.path)
  change Path engine .linuxRV a.b [observe (address l.actualEntry 1184) 1184 s,observe (address l.actualEntry 1188) 1188 u,
       observe (address l.actualEntry 1192) 1192 v] s t at path
  rw [events] at path
  have scope : Scoped .linuxRV a.b ((roundLog a.b cur i).take 3) :=
    fun ev he => roundScope e small read ev (List.mem_of_mem_take he)
  obtain ⟨change,count⟩ := stepScratch e.geometry small wrote st.count
  have keep {j : Nat} {val : Address} (ne : xreg j ≠ xreg 28) (before : HasWord s j val) :
      HasWord t j val := by
    apply HasWord.storeKeep
    exact before.skip.regKeep ne
  have done := loopChange (t := t) e st.loop change p3 (by
    intro j val hj prior
    apply keep _ prior
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  exact ⟨_,.block path scope,⟨done,st.input.preserved e.geometry change.kept,st.size,count,
    st.copied.next e.geometry st.size idx wrote⟩,keep (by decide) h.src,keep (by decide) h.dst,
    keep (by decide) h.left,keep (by decide) h.base⟩

end Sig

theorem inst1250 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 1250).run s = .ok (.BTYPE (20,rr 0,rr 5,.BEQ)) s := by
  change (encdec_backwards 0x00028a63).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst1254 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 1254).run s = .ok (.LOAD (0,rr 10,rr 28,true,1)) s := by
  change (encdec_backwards 0x00054e03).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst1258 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 1258).run s = .ok (.STORE (0,rr 28,rr 7,1)) s := by
  change (encdec_backwards 0x01c38023).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst1262 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1262).run s = .ok (.C_ADDI (1,rr 10)) s := by
  change (encdec_compressed_backwards 0x0505).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst1264 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1264).run s = .ok (.C_ADDI (1,rr 7)) s := by
  change (encdec_compressed_backwards 0x0385).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst1266 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1266).run s = .ok (.C_ADDI (-1,rr 5)) s := by
  change (encdec_compressed_backwards 0x12fd).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst1268 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 1268).run s = .ok (.C_J (-9)) s := by
  change (encdec_compressed_backwards 0xb7fd).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

namespace Alpn

def roundLog (b : Buffers) (cur : Address) (i : Nat) : List Event :=
  [⟨address b.entry 1250,fetchWidth (address b.entry 1250) 1250,[]⟩,
   ⟨address b.entry 1254,fetchWidth (address b.entry 1254) 1254,[(.read,plus cur i,1)]⟩,
   ⟨address b.entry 1258,fetchWidth (address b.entry 1258) 1258,[(.write,plus b.stage i,1)]⟩,
   ⟨address b.entry 1262,fetchWidth (address b.entry 1262) 1262,[]⟩,
   ⟨address b.entry 1264,fetchWidth (address b.entry 1264) 1264,[]⟩,
   ⟨address b.entry 1266,fetchWidth (address b.entry 1266) 1266,[]⟩,
   ⟨address b.entry 1268,fetchWidth (address b.entry 1268) 1268,[]⟩]

theorem roundScope (e : Loaded l a) (hi : i < 4080)
    (read : inside a.b.input (plus cur i) 1) : Scoped .linuxRV a.b (roundLog a.b cur i) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1250)
    (by change 1250 + _ ≤ 1482;have := (fw 1250).2;omega) (fw 1250).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1254)
    (by change 1254 + _ ≤ 1482;have := (fw 1254).2;omega) (fw 1254).1 (singleAccess
      (x := (.read,plus cur i,1)) (show reads .linuxRV a.b (plus cur i) 1 from .inr (.inl read)))) ?_
  refine Scoped.cons (g.observed (d := 1258)
    (by change 1258 + _ ≤ 1482;have := (fw 1258).2;omega) (fw 1258).1 (singleAccess
      (x := (.write,plus a.b.stage i,1))
      (show writes .linuxRV a.b (plus a.b.stage i) 1 from .inr (.inr (.inl (g.stage_byte hi).1))))) ?_
  refine Scoped.cons (g.observed (d := 1262)
    (by change 1262 + _ ≤ 1482;have := (fw 1262).2;omega) (fw 1262).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1264)
    (by change 1264 + _ ≤ 1482;have := (fw 1264).2;omega) (fw 1264).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1266)
    (by change 1266 + _ ≤ 1482;have := (fw 1266).2;omega) (fw 1266).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1268)
    (by change 1268 + _ ≤ 1482;have := (fw 1268).2;omega) (fw 1268).1 noAccess) ?_
  exact .empty

structure CopiedByte (l : Load .linuxRV) (a : Invocation) (s : RAMMachine)
    (cur : Address) (payload xs : Wire) (q : Offers) (mark : Address) (i : Nat) : Prop where
  stage : Staging l a s 1262 cur payload xs q mark (i+1)
  src : HasWord s 10 (plus cur i)
  dst : HasWord s 7 (plus a.b.stage i)
  left : HasWord s 5 (BitVec.ofNat 64 (payload.length - i))
  base : HasWord s 6 a.b.stage

theorem copyByte (e : Loaded l a) (c : Children RAMMachine)
    (h : CopyAt .alpn l a s cur payload xs q mark i) (hi : i < payload.length) :
    ∃ t, Route engine .linuxRV a.b c (((roundLog a.b cur i).take 3).map Observation.step) s t ∧
      CopiedByte l a t cur payload xs q mark i := by
  have st := h.stage
  have small := Nat.lt_of_lt_of_le hi st.size
  have f := st.loop.scan.exit
  have idx : i < payload.length := hi
  obtain ⟨read,byte⟩ := st.input.payloadByte idx
  have ok := e.geometry.stage_byte small
  have nz := remainingPositive st.size hi
  have branch := one_branch e f.pc (lhs := 5) (rhs := 0) (target := 1270)
    (by decide +kernel) (inst1250 s (e.controls _ f.pc.frame).2.2) .eq 20 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) h.left rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_neg nz] at branch
  let u := skipStep l.actualEntry 1250 s
  have p1 : At (a := a) l u 1254 := branch.2
  obtain ⟨r1,p2⟩ := one_load1 e p1 (src := 10) (dst := 28)
    (by decide +kernel) (inst1254 u (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.src.skip 0 rfl (plus cur i)
    (by change plus cur i + 0#64 = _;simp) ⟨by decide,Nat.mod_one _,.inr (.inl read)⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have data : mappedBytes (mapping a u) (plus cur i) 1 = payload[i].toBitVec := by
    rw [readByte,show bytes a u = bytes a s from bytes_mem_congr rfl,byte]
  rw [data] at r1 p2
  let v := regStep l.actualEntry 1254 u 28 (payload[i].toBitVec.zeroExtend 64)
  change At (a := a) l v 1258 at p2
  have value : HasWord v 28 (payload[i].toBitVec.zeroExtend 64) := word_set (validReg _ (by decide)) _
  have dst : HasWord v 7 (plus a.b.stage i) := h.dst.skip.regKeep (by decide)
  have ok2 : canWrite a.b (plus a.b.stage i) 1 :=
    ⟨by decide,Nat.mod_one _,.inr (.inr (.inl ok.1))⟩
  obtain ⟨r2,p3⟩ := one_store1 e p2 (base := 7) (src := 28)
    (by decide +kernel) (inst1258 v (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _
    (plus a.b.stage i) dst value 0 rfl (by change plus a.b.stage i + 0#64 = _;simp) ok2 (Nat.mod_one _)
  have trunc : (payload[i].toBitVec.zeroExtend 64).setWidth (8*1) = payload[i].toBitVec := by simp
  rw [trunc] at r2 p3
  let t := storeStep l.actualEntry 1258 v (a.physical (plus a.b.stage i)) 1 payload[i].toBitVec
  change At (a := a) l t 1262 at p3
  have wrote : ByteWrite (bytes a s) (bytes a t) (plus a.b.stage i) payload[i] := by
    rw [show bytes a s = bytes a v from bytes_mem_congr rfl]
    exact storeOctet (s := v) e 1258 ok2 (subvalid e.geometry.staging ok.1) payload[i]
  have events :
      [observe (address l.actualEntry 1250) 1250 s,observe (address l.actualEntry 1254) 1254 u,
       observe (address l.actualEntry 1258) 1258 v] = (roundLog a.b cur i).take 3 := by
    have fromReg : reg u .x10 = plus cur i := reg10 h.src.skip
    have toReg : reg v .x7 = plus a.b.stage i := by
      change v.regs.get? .x7 = some (plus a.b.stage i) at dst
      simp [reg,dst]
    unfold roundLog
    rw [e.located.entry,← fromReg,← toReg];rfl
  have path := branch.1.path.append (r1.path.append r2.path)
  change Path engine .linuxRV a.b [observe (address l.actualEntry 1250) 1250 s,observe (address l.actualEntry 1254) 1254 u,
       observe (address l.actualEntry 1258) 1258 v] s t at path
  rw [events] at path
  have scope : Scoped .linuxRV a.b ((roundLog a.b cur i).take 3) :=
    fun ev he => roundScope e small read ev (List.mem_of_mem_take he)
  obtain ⟨change,count⟩ := stepScratch e.geometry small wrote st.count
  have keep {j : Nat} {val : Address} (ne : xreg j ≠ xreg 28) (before : HasWord s j val) :
      HasWord t j val := by
    apply HasWord.storeKeep
    exact before.skip.regKeep ne
  have done := loopChange (t := t) e st.loop change p3 (by
    intro j val hj prior
    apply keep _ prior
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  exact ⟨_,.block path scope,⟨done,st.input.preserved e.geometry change.kept,st.size,count,
    st.copied.next e.geometry st.size idx wrote⟩,keep (by decide) h.src,keep (by decide) h.dst,
    keep (by decide) h.left,keep (by decide) h.base⟩

end Alpn

end Quic.OnClientHello.RISCV64
