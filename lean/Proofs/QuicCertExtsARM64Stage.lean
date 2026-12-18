import Expected.QuicCertExtsARM64Machine
import Proofs.QuicCertExtsARM64Children
import Proofs.QuicCertExtsGrants

namespace Quic.CertExts.ARM64
open Arm64
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load Profile)
open Quic.CertExts.Registered

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s : State} {i : Nat} {j : Site} {bs : List UInt8}

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

structure Staged (a : Invocation os) (s : State) (j : Site) (i : Nat) (bs : List UInt8) : Prop where
  pc : s.pc = a.b.derEntry
  stack : s.sp = a.b.childSP os.profile
  link : s.readReg64 .lr = a.b.resume os.profile j
  live : s.status = .Running
  base : Quic.DerNext.ARM64.input s = a.b.base
  count : Quic.DerNext.ARM64.count s = a.b.stage os.profile
  dest : Quic.DerNext.ARM64.output s = a.b.slot os.profile 16
  offset : Quic.DerNext.ARM64.offsetWord s = BitVec.ofNat 64 i
  extent : (s.mem.read64 (a.b.stage os.profile)).toNat = bs.length
  content : DerNext.slice s.mem.read8 (a.b.base + BitVec.ofNat 64 i) bs.length = bs
  text : Text a s.mem
  read : ∀ v n, inside (a.b.stack os.profile) v n → s.mem.canRead v n = true
  window : ∀ v n, inside a.b.window v n → s.mem.canRead v n = true
  write : ∀ v n, inside (a.b.scratch os.profile) v n → s.mem.canWrite v n = true

theorem resumeFetch (h : Staged a s j i bs) :
    (a.b.resume os.profile j).toNat % 4 = 0 ∧ s.mem.canExec (a.b.resume os.profile j) 4 = true := by
  let n := match j with
    | .wrapper => 21 | .item => 39 | .oid => 54 | .field => 105 | .octets => 126
  have fit : n < words.length := by
    change n < 196
    cases j <;> simp [n]
  have pc : a.b.resume os.profile j = a.b.entry + BitVec.ofNat 64 (4*n) := by
    cases os <;> cases j <;> rfl
  rw [pc]
  have w := h.text.wrapper ⟨n,fit⟩
  exact ⟨w.1,w.2.1⟩

theorem stagedEntry (e : Loaded l a) (w : Within a.b i bs.length) (h : Staged a s j i bs) :
    Quic.DerNext.ARM64.alignedKey (os := os) (a.callee.der j) s = derKey os.profile a.b j i bs ∧
    Quic.DerNext.ARM64.AlignedLoaded os (a.callee.der j) s := by
  have r := e.link
  have g := e.geometry
  have sz : DerNext.prefixSize os.profile = 8 := by cases os <;> rfl
  have key : Quic.DerNext.ARM64.alignedKey (os := os) (a.callee.der j) s = derKey os.profile a.b j i bs := by
    let x := a.callee.der j
    change (⟨x.actualEntry, Quic.DerNext.ARM64.input s + Quic.DerNext.ARM64.offsetWord s, Quic.DerNext.ARM64.count s, Quic.DerNext.ARM64.output s, s.sp,
      DerNext.callReturn x, DerNext.slice s.mem.read8 (Quic.DerNext.ARM64.input s + Quic.DerNext.ARM64.offsetWord s)
        (s.mem.read64 (Quic.DerNext.ARM64.count s)).toNat⟩ : DerNext.Public) = _
    unfold x derKey
    rw [← r.child j,h.base,h.offset,h.count,h.dest,h.stack,r.resume,h.extent,h.content]
  refine ⟨key,r.identity j,h.pc.trans (r.child j),?_,?_,?_,?_⟩
  · rw [← r.child j]
    exact h.text.prefixCode
  · rw [h.count]
    exact h.read _ _ (g.slotInside (off := 8) (n := 8) (by decide) (by decide)).2
  · rw [key,h.base,h.offset]
    exact ⟨a.b.extent,g.derAligned j bs w,fun k hi => h.window _ _ (g.windowRead hi)⟩
  · obtain ⟨sub,entry,member,pc,call⟩ := r.sub g j
    rw [sz] at entry pc
    have ret : DerNext.callReturn sub = a.b.resume os.profile j :=
      (congrArg (fun x => x + BitVec.ofNat 64 os.profile.callLength) call).trans (r.resume j)
    have lower : Quic.DerNext.ARM64.key (os := os) sub (Quic.DerNext.ARM64.afterPrefix s) =
        DerNext.suffixKey os.profile (derKey os.profile a.b j i bs) := by
      rw [← key]
      unfold Quic.DerNext.ARM64.alignedKey Quic.DerNext.ARM64.key DerNext.suffixKey
      rw [pc,← r.child j,sz]
      simp only [DerNext.callReturn,call]
    refine ⟨sub,by rw [pc,← r.child j],call,⟨entry,member⟩,?_,?_,h.live,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [lower]
      exact g.derCall j bs w
    · change DerNext.address s.pc 8 = sub.actualEntry
      rw [pc,h.pc]
    · rw [pc]
      exact h.text.parser
    · change s.mem.canRead (Quic.DerNext.ARM64.count s) 8 = true
      rw [h.count]
      exact h.read _ _ g.countInside
    · change ∀ k < (s.mem.read64 (Quic.DerNext.ARM64.count s)).toNat,
        s.mem.canRead (DerNext.address (Quic.DerNext.ARM64.input s + Quic.DerNext.ARM64.offsetWord s) k) 1 = true
      rw [h.count,h.extent,h.base,h.offset]
      exact fun k hk => h.window _ _ (g.borrowRead w hk)
    · change ∀ k < 3, s.mem.canWrite (DerNext.address (Quic.DerNext.ARM64.output s) (8*k)) 8 = true
      rw [h.dest]
      exact fun k hk => h.write _ _ (g.derWrite hk)
    · change s.sp.toNat % 16 = 0
      rw [h.stack]
      cases os <;> exact g.facts.aligned
    · exact h.link.trans ret.symm
    · rw [ret]
      exact (resumeFetch h).1
    · rw [ret]
      exact (resumeFetch h).2
    · rw [pc,ret]
      cases os <;> exact g.returnOutside j

end Quic.CertExts.ARM64
