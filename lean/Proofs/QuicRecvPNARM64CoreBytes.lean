import Proofs.QuicRecvPNARM64Encoding

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

theorem frameBytesOutside {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {a : Nat}
    (outside : ¬ (localStack os.profile s.machine.sp).Contains (BitVec.ofNat 64 a)) :
    memoryBytes (frameSavedMemory s.machine) a = entryBytes s a := by
  exact congrArg UInt8.ofBitVec (frameRead8Outside loaded _ outside)

theorem marshalByteOutside {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) (m : Memory) (v : Word) (a : Nat)
    (limit : a < 2^64) (outside : ¬ (localStack os.profile s.machine.sp).Contains (BitVec.ofNat 64 a))
    (off : Nat) (bounds : off + 8 ≤ 112) :
    memoryBytes (m.write64 (addr (localStack os.profile s.machine.sp).base off) v) a =
      memoryBytes m a := by
  let frame := localStack os.profile s.machine.sp
  have stackValid := loaded.geom.valid (stackRegion os.profile s.machine.sp) (by simp)
  have valid : frame.Valid := by
    unfold frame localStack Region.Valid
    change (stackRegion os.profile s.machine.sp).base.toNat + privateStackSize os.profile ≤ 2^64
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) stackValid
  have frameSize : frame.size = 112 := frameBytes
  have natOf := addrNat valid (show off < frame.size by omega)
  have noWrap : (addr frame.base off).toNat + 8 ≤ 2^64 := by
    change (addr frame.base off).toNat = frame.base.toNat + off at natOf
    rw [natOf]
    have size : frame.base.toNat + frame.size ≤ 2^64 := valid
    omega
  rw [memoryBytesWrite _ _ _ _ noWrap limit]
  apply if_neg
  intro inside
  apply outside
  change (addr frame.base off).toNat = frame.base.toNat + off at natOf
  rw [natOf] at inside
  change frame.Contains (BitVec.ofNat 64 a)
  rw [Region.Contains, BitVec.toNat_ofNat, Nat.mod_eq_of_lt limit]
  omega

theorem insertCore {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {core : Memory} {i : Nat}
    (witness : InsertResult l s i core) (within : i ≤ (machineCount s).toNat)
    (legal : (machineCount s).toNat ≤ 12) (a : Address)
    (outside : ¬ (localStack os.profile s.machine.sp).Contains a) :
    memoryBytes core a.toNat =
      rangeImage (entryBytes s) s.layout.space.base.toNat
        (insertRanges (machineRanges s) i (machinePacket s).toNat) a.toNat := by
  obtain ⟨q, x, args, qmem, index, packet, eq⟩ := witness
  let linked := branchLink x (Linked.insertEntry l)
  have wspace : Quic.RangeInsert.ARM64.w linked 0 = s.layout.space.base := args.space
  have live := spaceLimit loaded
  have fit : (Quic.RangeInsert.ARM64.w linked 0).toNat + Quic.RangeInsert.spaceSize ≤ 2^64 := by
    rw [wspace]
    exact live
  have formula := congrFun (Quic.RangeInsert.ARM64.byte_bridge linked fit) a.toNat
  rw [wspace] at formula
  obtain ⟨count, ix, pn⟩ := insertMarshalledWords loaded args.space args.index args.packet args.memory
  have ct : q.mem.read64 (s.layout.space.base + 72) = machineCount s := qmem ▸ originalCountAt loaded
  simp only [Quic.RangeInsert.ARM64.bytes, if_pos a.isLt] at formula
  rw [eq]
  change memoryBytes (Quic.RangeInsert.ARM64.callMemory linked) a.toNat = _
  change memoryBytes (Quic.RangeInsert.ARM64.callMemory linked) a.toNat = _ at formula
  rw [formula, count, ct, ix, index, pn, packet]
  let helperMem := Quic.RangeInsert.ARM64.bytes linked.mem
  have rew (n : Nat) (bound : n < 2^64)
      (apart : ¬ (localStack os.profile s.machine.sp).Contains (BitVec.ofNat 64 n)) :
      helperMem n = entryBytes s n := by
    simp only [helperMem, Quic.RangeInsert.ARM64.bytes, if_pos bound]
    change memoryBytes x.mem n = _
    rw [args.memory, marshalByteOutside loaded _ _ _ bound apart 104 (by decide),
      marshalByteOutside loaded _ _ _ bound apart 96 (by decide), qmem]
    exact frameBytesOutside loaded apart
  have direct := rew a.toNat a.isLt (by simpa only [BitVec.ofNat_toNat])
  rw [← rangeLength s]
  have pure := congrFun (insertImage _ _ i (UInt64.ofBitVec (machinePacket s)) _
    (machineEncoding s) ((rangeLength s).symm ▸ within) ((rangeLength s).symm ▸ legal)) a.toNat
  simp only [UInt64.toNat_ofBitVec] at pure
  rw [← pure]
  change Quic.RangeInsert.memoryAfter helperMem _ _ _ _ _ = _
  unfold Quic.RangeInsert.memoryAfter
  split
  · split
    · rfl
    · split
      · rfl
      · split
        · rename_i enabled noCount noSingleton shift
          have orig : s.layout.space.base.toNat ≤ a.toNat - 16 ∧
              a.toNat - 16 < s.layout.space.base.toNat + spaceSize := by
            have nextMax : Quic.RangeInsert.nextCount (machineRanges s).length i ≤ 12 := by
              simp [Quic.RangeInsert.nextCount, enabled.1, Quic.RangeInsert.capacity]; omega
            simp [Quic.RangeInsert.slotAddress, spaceSize] at shift ⊢
            omega
          exact rew _ (by omega) (natSpaceOutside loaded orig)
        · exact direct
  · exact direct

theorem directWordCore {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {i : Nat} (idx : i < (machineRanges s).length)
    (legal : (machineCount s).toNat ≤ 12) (high : Bool) (v : Word) (a : Address)
    (outside : ¬ (localStack os.profile s.machine.sp).Contains a) :
    memoryBytes ((frameSavedMemory s.machine).write64
      (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base i + BitVec.ofNat 64 (if high then 8 else 0)) v) a.toNat =
      rangeImage (entryBytes s) s.layout.space.base.toNat
        (modifyRanges (machineRanges s) i v.toNat high) a.toNat := by
  let k := if high then 8 else 0
  have kBound : k ≤ 8 := by cases high <;> decide
  have iBound : i < 12 := by rw [rangeLength] at idx; omega
  have base := rangeAddrValue loaded i k iBound kBound
  have limit := spaceLimit loaded
  have fit : (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base i + BitVec.ofNat 64 k).toNat + 8 ≤ 2^64 := by
    rw [base]
    simp [slotAddress, rangesOffset, spaceSize] at *
    omega
  change memoryBytes ((frameSavedMemory s.machine).write64
    (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base i + BitVec.ofNat 64 k) v) a.toNat = _
  rw [memoryBytesWrite _ _ _ _ fit a.isLt, base, ← modifyImage _ _ _ _ high _ (machineEncoding s) idx]
  unfold wordStore
  split
  · rfl
  · exact frameBytesOutside loaded (by simpa only [BitVec.ofNat_toNat])

theorem bridgeBaseByte {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {i : Nat} (next : i+1 < (machineRanges s).length)
    (legal : (machineCount s).toNat ≤ 12) (a : Nat) (limit : a < 2^64)
    (outside : ¬ (localStack os.profile s.machine.sp).Contains (BitVec.ofNat 64 a)) :
    memoryBytes (bridgeWordMemory s i) a =
      wordStore (entryBytes s) (slotAddress s.layout.space.base.toNat i) (machineRanges s)[i+1].lo a := by
  let p := Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base i
  have bound : i < 12 := by rw [rangeLength] at next; omega
  have addr : p.toNat = slotAddress s.layout.space.base.toNat i := by
    simpa only [BitVec.add_zero] using rangeAddrValue loaded i 0 bound (by decide)
  have fit : p.toNat + 8 ≤ 2^64 := by
    rw [addr]
    have lim := spaceLimit loaded
    simp [slotAddress, rangesOffset, spaceSize] at *
    omega
  unfold bridgeWordMemory lowerWordMemory
  change memoryBytes (((frameSavedMemory s.machine).write64 p (machinePacket s)).write64 p _) a = _
  rw [memoryBytesWrite _ _ _ _ fit limit, (activeRangeWords loaded next).1, addr]
  unfold wordStore
  split
  · rfl
  · rename_i outsideSlot
    rw [memoryBytesWrite _ _ _ _ fit limit, addr, wordStore, if_neg outsideSlot]
    exact frameBytesOutside loaded outside

theorem bridgeCore {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {core : Memory} {i : Nat} {q x : State}
    (args : RemoveArguments l s q x) (pre : q.mem = bridgeWordMemory s i)
    (qCount : q.mem.read64 (s.layout.space.base + 72) = machineCount s)
    (index : (w q 13).toNat = i+1)
    (eq : core = Quic.RangeRemove.ARM64.callMemory (branchLink x (Linked.removeEntry l)))
    (next : i+1 < (machineRanges s).length) (legal : (machineCount s).toNat ≤ 12) (a : Address)
    (outside : ¬ (localStack os.profile s.machine.sp).Contains a) :
    memoryBytes core a.toNat =
      rangeImage (entryBytes s) s.layout.space.base.toNat
        ((Update.bridge i).record (machinePacket s).toNat (machineRanges s)) a.toNat := by
  let linked := branchLink x (Linked.removeEntry l)
  have wspace : linked.readReg64 (.gpr 0) = s.layout.space.base := args.space
  have live := spaceLimit loaded
  have fit : (linked.readReg64 (.gpr 0)).toNat + Quic.RangeRemove.spaceSize ≤ 2^64 := by
    rw [wspace]
    exact live
  have formula := congrFun (Quic.RangeRemove.ARM64.byte_bridge linked fit) a.toNat
  rw [wspace] at formula
  obtain ⟨count, ix⟩ := removeMarshalledWords loaded args.space args.index args.memory
  simp only [Quic.RangeRemove.ARM64.bytes, if_pos a.isLt] at formula
  change memoryBytes (Quic.RangeRemove.ARM64.callMemory linked) a.toNat = _ at formula
  rw [eq, formula, count, qCount, ix, index, ← rangeLength s]
  let helperMem := Quic.RangeRemove.ARM64.bytes linked.mem
  let pureMem := wordStore (entryBytes s) (slotAddress s.layout.space.base.toNat i) (machineRanges s)[i+1].lo
  have rew (n : Nat) (bound : n < 2^64)
      (apart : ¬ (localStack os.profile s.machine.sp).Contains (BitVec.ofNat 64 n)) :
      helperMem n = pureMem n := by
    simp only [helperMem, Quic.RangeRemove.ARM64.bytes, if_pos bound]
    change memoryBytes x.mem n = _
    rw [args.memory, marshalByteOutside loaded _ _ _ bound apart 96 (by decide), pre]
    exact bridgeBaseByte loaded next legal n bound apart
  have direct := rew a.toNat a.isLt (by simpa only [BitVec.ofNat_toNat])
  have pure := congrFun (bridgeImage (entryBytes s) s.layout.space.base.toNat i
    (machineRanges s) (machineEncoding s) next ((rangeLength s).symm ▸ legal)) a.toNat
  rw [show (Update.bridge i).record (machinePacket s).toNat (machineRanges s) =
    (Update.bridge i).record 0 (machineRanges s) from rfl, ← pure]
  change Quic.RangeRemove.memoryAfter helperMem _ _ _ _ =
    Quic.RangeRemove.memoryAfter pureMem _ _ _ _
  unfold Quic.RangeRemove.memoryAfter
  split
  · split
    · rfl
    · split
      · rename_i active noCount shift
        have cnt : (machineRanges s).length ≤ 12 := (rangeLength s).symm ▸ legal
        have orig : s.layout.space.base.toNat ≤ a.toNat + 16 ∧
            a.toNat + 16 < s.layout.space.base.toNat + spaceSize := by
          simp [Quic.RangeRemove.slotAddress, spaceSize] at shift ⊢
          omega
        exact rew _ (by omega) (natSpaceOutside loaded orig)
      · exact direct
  · exact direct

end Quic.RecvPN.ARM64
