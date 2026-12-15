import Proofs.QuicStreamResetLocalRISCV64Alu
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalRISCV64Entry

noncomputable section

namespace Quic.StreamResetLocal.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine} {p : Buffers}


def decisionTrace (p : Buffers) (stream : Nat) :=
  recordTrace p stream ++ [event p 16,event p 18,event p 20,event p 22,event p 26]

def updateTrace (p : Buffers) (stream : Nat) (done : Bool) : List Event :=
  [event p 30,event p 32,event p 36] ++ [event p 40,event p 44] ++ (if done then [] else [event p 48]) ++
    [event p 52] ++ [event p 56 [(.write,p.state + BitVec.ofNat 64 (StreamDrop.flagsField stream),8)]]

theorem decidePath (e : Loaded l a) :
    let p := buffers a
    let f := flags (original a) (origin a)
    ∃ t, Steps l.actualEntry (decisionTrace p (origin a)) a.initial t ∧
      At (a := a) l t (if f.getLsbD 11 then 64 else 30) ∧
      Control a t ∧ HasWord t 13 (streamPtr a) ∧ HasWord t 5 (f) ∧
      ∀ i < p.extent, current a t i = (recordCode (origin a) (errorCode a)).apply (original a) i := by
  obtain ⟨s,ran,pc,ctl,pt,w,view⟩ := record e
  obtain ⟨t,br,next,ct,pt',wf,same⟩ := testReset e ctl pc pt _ w
  exact ⟨t,steps_append ran br,next,ct,pt',wf,same.symm ▸ view⟩

theorem mark (e : Loaded l a) (ctl : Control a s) (pc : At (a := a) l s 30)
    (pointer : HasWord s 13 (streamPtr a)) (f : Address) (wf : HasWord s 5 (f)) :
    let p := buffers a
    ∃ t, Steps l.actualEntry ([event p 30,event p 32,event p 36] ++ [event p 40,event p 44] ++
        (if f.getLsbD 8 then [] else [event p 48]) ++ [event p 52]) s t ∧
      At (a := a) l t 56 ∧ Control a t ∧ HasWord t 13 (streamPtr a) ∧
      HasWord t 5 (resetFlags f) ∧ current a t = current a s := by
  obtain ⟨u,base,pc1,c1,p1,f1,m1⟩ := markReset e ctl pc pointer f wf
  obtain ⟨v,br,pc2,c2,p2,f2,m2⟩ := testReceiver e c1 pc1 p1 _ f1
  rw [baseBit] at pc2
  cases bit : f.getLsbD 8
  · rw [bit] at pc2
    obtain ⟨w,stop,pc3,c3,p3,f3,m3⟩ := markStop e c2 pc2 p2 _ f2
    obtain ⟨t,last,pc4,c4,p4,f4,m4⟩ := clearPending e c3 pc3 p3 _ f3
    have eq := resetMask f
    rw [bit] at eq
    refine ⟨t,steps_append (steps_append (steps_append base br) stop) last,pc4,c4,p4,?_,
      m4.trans (m3.trans (m2.trans m1))⟩
    rw [← eq]; exact f4
  · rw [bit] at pc2
    obtain ⟨t,last,pc3,c3,p3,f3,m3⟩ := clearPending e c2 pc2 p2 _ f2
    have eq := resetMask f
    rw [bit] at eq
    refine ⟨t,steps_append (steps_append (steps_append base br) (.stop v)) last,pc3,c3,p3,?_,
      m3.trans (m2.trans m1)⟩
    rw [← eq]; exact f3

theorem prepare (e : Loaded l a) (ctl : Control a s) (pc : At (a := a) l s 30)
    (pointer : HasWord s 13 (streamPtr a)) (wf : HasWord s 5 (flags (original a) (origin a)))
    (view : ∀ i < (buffers a).extent,
      current a s i = (recordCode (origin a) (errorCode a)).apply (original a) i) :
    let p := buffers a
    ∃ t, Steps l.actualEntry (updateTrace p (origin a) ((flags (original a) (origin a)).getLsbD 8)) s t ∧
      At (a := a) l t 60 ∧ Control a t ∧
      ∀ i < p.extent, current a t i = updated (original a) (origin a) (errorCode a) i := by
  obtain ⟨u,ran,next,ct,ptr,flag,same⟩ := mark e ctl pc pointer _ wf
  obtain ⟨t,wrote,atCall,ct',_,stored⟩ := saveFlags e ct next ptr _ flag
  refine ⟨t,steps_append ran wrote,atCall,ct',?_⟩
  rw [stored,same]
  exact StreamDrop.apply_view view (recordFlags _ _)

end Quic.StreamResetLocal.RISCV64
