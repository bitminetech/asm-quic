import Proofs.QuicTPReadX86CopyEdge

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}


structure CopyGrant (a : Invocation os) : Prop where
  code : CopyCode os.profile a.b (copyResume a.b)
  image : ∀ s, Framed a s → Quic.Copy.X86_64.HasImage (a.b.child .copy) s.mem
  target : canonical (a.b.child .copy) = true

def copyCall (a : Invocation os) := copyLoad os (a.calls (tokenSite os))

theorem copyBinding (e : Loaded l a) :
    (copyCall a).actualEntry = a.b.child .copy ∧
    Quic.Copy.Registered.continuation (copyCall a) = copyResume a.b := by
  have pos := e.located.child (tokenSite os)
  rw [show (callSite (tokenSite os)).kind = .copy by cases os <;> rfl] at pos
  have ret := copyResumeAddress e
  cases os <;> exact ⟨pos.symm,ret⟩

private theorem separateCopy {r : Region} {dst : Address} (fit : r.Valid)
    (sep : (Region.mk dst 16).Disjoint r) (x : Address) (hit : Quic.Copy.Inside dst 16 x)
    (i : Nat) (hi : i < r.size) : x ≠ Quic.Copy.address r.base i := by
  intro eq
  apply sep x hit
  rw [eq,Quic.Copy.address,Region.Contains,Quic.HeapAlloc.Registered.offset_nat fit (d := i)
    (w := 1) hi (by decide)]
  omega

theorem CopyArrived.certify (h : CopyArrived a s cur last wire q) (e : Loaded l a)
    (z : CopyGrant a) (seg : Segment a.b m cur last v) (sz : v.length = 16)
    (aligned : tokenMask os.profile a.b cur = 0) :
    ∃ input : Quic.Copy.X86_64.Loaded (copyOS os) (copyCall a),
      input.cpu = s ∧ input.entry.count = 16 ∧
      Quic.Copy.X86_64.key input = copyKey os.profile a.b cur (copyResume a.b) ∧
      (Quic.Copy.X86_64.registered (copyOS os)).entry (copyCall a) ⟨copyCall a,input⟩ := by
  have g := e.geometry
  have area := g.copyArea z.code seg sz aligned
  obtain ⟨placed,ret⟩ := copyBinding e
  have stk : os.profile.stack = 8 := by cases os <;> rfl
  have arg : copyCountOffset os.profile = 80 := by cases os <;> rfl
  have len : Quic.Copy.Registered.imageSize os.profile + (if os.profile = .linuxRV then 2 else 0) =
      Quic.Copy.X86_64.image.length := by cases os <;> rfl
  have entry : ∃ input : Quic.Copy.X86_64.Entry (copyCall a).actualEntry s, input.count = 16 := by
    rw [placed]
    refine ⟨⟨h.pc,h.live,h.df,z.image _ h.frame,16,?_,by decide,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
    · rw [h.arg,read_word _ _ (subvalid g.stack (g.frameRead (d := 80) (by cases os <;> decide) (by decide)))]
      exact h.count
    · rw [h.src];exact area.srcValid
    · rw [h.dst];exact area.dstValid
    · rw [h.dst,h.src];exact area.separatedSource
    · rw [h.dst]
      exact fun x hx i hi => separateCopy area.codeValid area.separatedImage x hx i (len.symm ▸ hi)
    · rw [h.dst,h.sp]
      exact fun x hx i hi => separateCopy area.stackValid area.separatedStack x hx i (stk.symm ▸ hi)
    · rw [h.dst,h.arg,← arg]
      exact separateCopy area.countValid area.separatedCount
    · rw [h.sp,g.child_aligned,stk]
    · rw [h.dst,h.src,h.arg,← arg]
      exact ⟨area.dstAligned,area.srcAligned,area.countAligned⟩
    · rw [h.returning]
      exact (e.executable _ (g.site (d := tokenOffset + 5) (by rw [size os];decide))).2
  obtain ⟨input,n⟩ := entry
  let state : Quic.Copy.X86_64.Loaded (copyOS os) (copyCall a) := ⟨s,input⟩
  have key : Quic.Copy.X86_64.key state = copyKey os.profile a.b cur (copyResume a.b) := by
    simp only [Quic.Copy.X86_64.key,state,placed,h.dst,h.src,h.arg,h.sp,ret,n,copyKey,arg]
  refine ⟨state,rfl,n,key,rfl,?_,h.returning.trans ret.symm⟩
  have eq : (copyOS os).profile = os.profile := by cases os <;> rfl
  rw [key,eq]
  exact area

end Quic.TPRead.X86_64
