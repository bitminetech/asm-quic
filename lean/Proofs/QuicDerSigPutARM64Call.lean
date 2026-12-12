import Proofs.QuicDerSigPutARM64Memory
import Proofs.QuicDerSigPutReference

namespace Quic.DerSigPut.ARM64
open Arm64
open Quic.Baseline (Address)
open Quic.DerIntPut (address address_add address_zero contains_address address_nat region slice slice_ext callReturn)

open Quic.Put24.Contract (Load Profile)

private theorem armReturnWidth (os : OS) :
    Quic.DerIntPut.returnWidth os.profile = 4 := by cases os <;> rfl

private theorem armIntegerSize (os : OS) :
    Quic.DerIntPut.imageExtent os.profile = 120 := by cases os <;> rfl

theorem callOffset (os : OS) (second : Bool) :
    nestedSite os.profile second + os.profile.callLength = (if second then 60 else 28) := by
  cases os <;> cases second <;> decide

theorem staysAtInteger {os : OS} {l callee : Load os.profile}
    (e : Loaded os l s) (bound : callee.actualEntry = nestedEntry l)
    (ret : Nat)
    (returnPC : callReturn callee = address l.actualEntry ret) (fits : ret + 4 ≤ 112) :
    ¬ (region callee.actualEntry 120).Contains (callReturn callee) := by
  rw [bound, returnPC, ← armIntegerSize os]
  have place := contains_address e.geometry.codeValid.1 (show ret < imageARM64.length from by
    change ret < 112
    omega)
  exact e.geometry.wrapperInteger _ place

theorem nestedLoad {os : OS} {l a b : Load os.profile} {s t : State}
    (e : Loaded os l s) (links : Linked l a b) (second : Bool)
    (pc : (if second then b else a).actualEntry = t.pc)
    (live : t.status = .Running)
    (image : Quic.DerIntPut.ARM64.HasImage (nestedEntry l) t.mem)
    (observed : ∀ p, t.mem.perm p = s.mem.perm p)
    (monotoneRead : ∀ p, s.mem.canRead p 1 = true → t.mem.canRead p 1 = true)
    (sameSource : ∀ p, (key (os := os) l s).source.Contains p → t.mem.read8 p = s.mem.read8 p)
    (args : let p := key (os := os) l s
     let q := integerKey os.profile p second (if second then 60 else 28)
     t.readReg64 .x0 = q.src ∧ t.readReg64 .x1 = q.dst ∧ t.readReg64 .x2 = q.written ∧
       t.sp = q.stack ∧ t.readReg64 .lr = q.returnPC) :
    Quic.DerIntPut.ARM64.Loaded os (if second then b else a) t ∧
      Quic.DerIntPut.ARM64.key (os := os) (if second then b else a) t =
        integerKey os.profile (key (os := os) l s) second (if second then 60 else 28) := by
  let p := key (os := os) l s
  let ret := if second then 60 else 28
  let q := integerKey os.profile p second ret
  let callee := if second then b else a
  have ce : callee.actualEntry = nestedEntry l := by
    cases second
    · exact links.firstEntry
    · exact links.secondEntry
  have cc : callee.actualCall = address l.actualEntry (nestedSite os.profile second) := by
    cases second
    · exact links.firstCall
    · exact links.secondCall
  have cr : callReturn callee = q.returnPC := by
    rw [callReturn, cc]
    change address (address l.actualEntry (nestedSite os.profile second)) os.profile.callLength = q.returnPC
    rw [address_add, callOffset]
    rfl
  have identity : callee.linkedEntry = Quic.DerIntPut.linkedEntry os.profile ∧
      callee.linkedCall ∈ Quic.DerIntPut.linkedCalls os.profile := by
    cases second
    · rw [show callee = a from rfl, links.firstIdentity.1, links.firstIdentity.2]
      cases os <;> decide
    · rw [show callee = b from rfl, links.secondIdentity.1, links.secondIdentity.2]
      cases os <;> decide
  have firstBound : p.r.bytes ≤ 35 := (scalar_size (Quic.DerIntPut.length_slice _ _ 32)).2.2
  have frameAligned : q.stack.toNat % 16 = 0 := by
    change (p.stackBase os.profile).toNat % 16 = 0
    rw [stackBaseNat e.geometry]
    have cap : stackBytes os.profile = 64 := by cases os <;> rfl
    rw [cap]
    change (p.sp.toNat - 64) % 16 = 0
    have lo : 64 ≤ p.sp.toNat := by
      have h := e.geometry.stackNonWrapping
      rwa [cap] at h
    have init := e.stackAligned
    change p.sp.toNat % 16 = 0 at init
    omega
  have frameAlignWord : (p.stackBase os.profile).toNat % 8 = 0 := by
    change q.stack.toNat % 8 = 0
    omega
  have limit : ret + 4 ≤ 112 := by cases second <;> decide
  have fitsReturn : ret + Quic.DerIntPut.returnWidth os.profile ≤ imageARM64.length := by
    rw [armReturnWidth os]
    exact limit
  have geometry := integerGeometry e.geometry firstBound second ret fitsReturn frameAlignWord
  obtain ⟨srcValid, srcInside⟩ := integerSourceFits e.geometry second ret
  obtain ⟨dstValid, dstInside⟩ := integerDestinationFits e.geometry firstBound second ret
  obtain ⟨_, countInside⟩ := integerCountFits e.geometry second ret
  have inputSame : slice t.mem.read8 q.src 32 = slice s.mem.read8 q.src 32 := by
    apply slice_ext
    intro i hi
    exact sameSource _ (srcInside _ (contains_address srcValid hi))
  have calleeKey : Quic.DerIntPut.ARM64.key (os := os) callee t = q := by
    unfold Quic.DerIntPut.ARM64.key Quic.DerIntPut.ARM64.src Quic.DerIntPut.ARM64.dst
      Quic.DerIntPut.ARM64.written
    rw [args.1, args.2.1, args.2.2.1, args.2.2.2.1, ce, cr, inputSame]
    cases second <;> simp [q, integerKey, p, key, scalarControl, address_zero]
  have continued : (callReturn callee).toNat % 4 = 0 ∧ t.mem.canExec (callReturn callee) 4 = true := by
    have hi : ret / 4 < words.length := by cases second <;> decide
    obtain ⟨align, exec, _⟩ := e.image ⟨ret / 4, hi⟩
    have advance : 4 * (ret / 4) = ret := by cases second <;> decide
    simp only [advance] at align exec
    rw [cr]
    change (address l.actualEntry ret).toNat % 4 = 0 ∧ t.mem.canExec (address l.actualEntry ret) 4 = true
    exact ⟨align, by simpa only [Memory.canExec, Memory.allPerm, observed] using exec⟩
  have calleeGeometry : Quic.DerIntPut.EntryGeometry os.profile
      (Quic.DerIntPut.ARM64.key (os := os) callee t) := by
    rw [calleeKey]
    exact geometry
  have calleeImage : Quic.DerIntPut.ARM64.HasImage callee.actualEntry t.mem := by
    rw [ce]
    exact image
  refine ⟨?_, calleeKey⟩
  refine { identity := identity
           geometry := calleeGeometry
           pc := pc.symm
           live := live
           image := calleeImage
           sourceReadable := ?_
           destinationWritable := ?_
           writtenWritable := ?_
           stackAligned := args.2.2.2.1 ▸ frameAligned
           link := args.2.2.2.2.trans cr.symm
           returnAligned := continued.1
           returnExecutable := continued.2
           returnOutside := staysAtInteger e ce ret (cr.trans (by rfl)) limit }
  · intro i hi
    rw [Quic.DerIntPut.ARM64.src, args.1]
    let off := if second then 32 else 0
    have offLt : off + i < 64 := by cases second <;> simp [off] <;> omega
    change t.mem.canRead (address (address p.src off) i) 1 = true
    rw [address_add]
    exact monotoneRead _ (e.sourceReadable (off + i) offLt)
  · intro i hi
    rw [Quic.DerIntPut.ARM64.dst, args.2.1]
    let off := 2 + if second then p.r.bytes else 0
    have offLt : off + i < 72 := by cases second <;> simp [off] <;> omega
    change t.mem.canWrite (address (address p.dst off) i) 1 = true
    rw [address_add]
    simpa only [Memory.canWrite, Memory.allPerm, observed] using e.destinationWritable (off + i) offLt
  · rw [Quic.DerIntPut.ARM64.written, args.2.2.1]
    let slot := if second then 6 else 5
    have range : slot < 8 := by cases second <;> decide
    have eq : q.written = address (p.stackBase os.profile) (8 * slot) := by cases os <;> cases second <;> rfl
    rw [eq]
    simpa only [Memory.canWrite, Memory.allPerm, observed] using e.stackWordWrite slot range

end Quic.DerSigPut.ARM64
