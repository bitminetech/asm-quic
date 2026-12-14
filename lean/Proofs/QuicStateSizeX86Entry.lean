import Proofs.QuicStateSizeX86Geometry

namespace Quic.StateSize.X86_64
open X86 Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.Layout.Registered (Observation)
open Quic.Layout.X86_64 (OS byteAt nonvolatile ambient)
open Quic.StateSize.Registered hiding Operand
open Quic.StreamDropRx.Registered (readsImage)
open Quic.HeapFree.X86_64 (addr)
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (atPC write cmp sum logic store)
open Quic.StreamDropRx.X86_64 (MemoryFrame address_inside)
open Quic.HeapAlloc.Registered (offset_nat)
variable {os : OS} {l : Load os.profile} {a : Invocation os}

theorem ready (e : Entry os l a) : Ready (registered os) l a (child l.actualEntry a.cpu) := by
  let s := a.cpu
  let u := child l.actualEntry s
  have key := childKeyCorrect e
  have cfg : (Quic.Layout.X86_64.key os a.child u).configExtent = 192 := by rw [key]; rfl
  have len : (Quic.Layout.X86_64.key os a.child u).outputExtent = 32 := by rw [key]; rfl
  refine ⟨?_,key,?_⟩
  · have stackAt (d : Nat) (hd : d ≤ 144) : (addr (work s) d).toNat = (work s).toNat+d :=
      offset_nat (stackValid e) (d := d) (w := 1) (by change d+1 ≤ 152; omega) (by decide)
    have align : (work s).toNat % 16 = 8 := stackAlignment e
    have out := stackPart e (d := 56) (n := 32) (by decide)
    have code := e.geometry.layoutValid
    rw [embedded e] at code
    have link : u.mem.readSize .q u.regs.rsp = a.child.actualCall + 5 := by
      rw [(locations e).2,BitVec.add_assoc]
      exact slot0 l.actualEntry s
    have st (d i : Nat) (h : d+i < 144) :
        ((buffers l a).stack os.profile).Contains (addr (work s) d + BitVec.ofNat 64 i) := by
      rw [(stackEq l a).1]
      exact scratchIn (stackOffset e h)
    have childAt (i : Nat) (hi : i < Quic.Layout.Registered.x86Image.length) :
        ((buffers l a).child os.profile).Contains (a.child.actualEntry + BitVec.ofNat 64 i) := by
      rw [embedded e]
      exact inside code hi
    change Nonempty (Quic.Layout.X86_64.Entry os a.child u)
    refine ⟨⟨a.readable,a.writable,a.executable,e.live,layoutImage e,(locations e).1.symm,link,?_,
      e.geometry.align.1,?_,?_,?_,e.df,?_,(stackPart e (d := 40) (n := 16) (by decide)).1,?_,
      (stackPart e (d := 0) (n := 8) (by decide)).1,code,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
    · rw [link,(locations e).2,BitVec.add_assoc]
      exact stepAt e 47 (by decide)
    · change (addr (work s) 40).toNat % 8 = 0; rw [stackAt _ (by decide)]; omega
    · change (addr (work s) 56).toNat % 8 = 0; rw [stackAt _ (by decide)]; omega
    · change (addr (work s) 0).toNat % 16 = 8; rw [stackAt _ (by decide)]; omega
    · rw [cfg]; exact e.geometry.inputValid
    · rw [len]; exact out.1
    · exact fun i hi => e.canonical ((buffers l a).child os.profile) (by simp) _ (childAt i hi)
    · rw [cfg]
      exact fun i hi => e.canonical (buffers l a).input (by simp) _ (inside e.geometry.inputValid hi)
    · exact fun i hi => e.canonical ((buffers l a).stack os.profile) (by simp) _ (st 40 i (by omega))
    · rw [len]
      exact fun i hi => e.canonical ((buffers l a).stack os.profile) (by simp) _ (st 56 i (by omega))
    · exact fun i hi => e.canonical ((buffers l a).stack os.profile) (by simp) _ (st 0 i (by omega))
    · rw [cfg]
      exact fun i hi => e.read (buffers l a).input (by simp) _ (inside e.geometry.inputValid hi)
    · exact fun i hi => e.read ((buffers l a).stack os.profile) (by simp) _ (st 40 i (by omega))
    · rw [len]
      intro i hi
      apply e.write ((buffers l a).scratch os.profile) (by simp)
      rw [(stackEq l a).2]
      exact stackOffset e (d := 56) (i := i) (by omega)
    · exact fun i hi => e.read ((buffers l a).stack os.profile) (by simp) _ (st 0 i (by omega))
    · exact fun i hi => e.executable ((buffers l a).child os.profile) (by simp) _ (childAt i hi)
    · rw [len,cfg]
      exact fun v hv => frameApart e (r := (buffers l a).input) (by simp) _ (out.2 v hv)
    · rw [len]
      intro v hv hit
      change (addr (work s) 56).toNat ≤ v.toNat ∧ _ at hv
      change _ ∧ v.toNat < (addr (work s) 40).toNat + 16 at hit
      rw [stackAt _ (by decide)] at hv hit
      omega
    · rw [len]
      intro v hv hit
      change (addr (work s) 56).toNat ≤ v.toNat ∧ _ at hv
      change _ ∧ v.toNat < (addr (work s) 0).toNat + 8 at hit
      rw [stackAt _ (by decide)] at hv hit
      omega
    · rw [len,← embedded e]
      exact fun v hv => frameApart e (r := (buffers l a).child os.profile) (by simp) _ (out.2 v hv)
    · rw [len]; exact layoutLink e
  · change Quic.Layout.evaluate (Quic.Layout.X86_64.key os a.child u).configExtent
      (Quic.Layout.X86_64.key os a.child u).outputExtent (byteAt u u.regs.rdi) = _
    rw [cfg,len]
    exact publicReference _ _ (configuration e)

end Quic.StateSize.X86_64
