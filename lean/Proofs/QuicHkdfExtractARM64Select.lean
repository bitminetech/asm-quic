import Proofs.QuicHkdfExtractARM64If
import Proofs.QuicHkdfExtractARM64Loop
import Proofs.QuicHkdfExtractARM64Words
namespace Quic.HkdfExtract.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


def selectLog38 (base : Address) (s : State) : List Segment :=
  [.body (testLog38 base)] ++
    if (reg s 0) = 0 then [] else
      [.body (checkLog39 base s)] ++
        if both s 840 (reg s 0) then wordsLog48 base s (reg s 0)
        else [.body (loopLog base s (reg s 0) 840 52)]

theorem select38 (e : Entry os base s) (h : At base s t 152)
    (hd : Headers s t.mem) (clear : Cleared s t.mem 840) :
    ∃ u, Outer (win os) base t (selectLog38 base s) u ∧
      Ready base s t u (reg s 0) 840 896 64 := by
  obtain ⟨v,p,atV,mem⟩ := test38 e h
  unfold selectLog38
  split
  next null =>
    rw [if_pos null] at atV
    refine ⟨v,.cons (.body p) (.done _),atV,?_,?_,?_⟩
    · rw [mem];exact hd
    · rw [mem];exact Filled.zero null clear
    · rw [mem];exact fun _ _ => rfl
  next ne =>
    rw [if_neg ne] at atV
    have g : Source (bottom s) 1200 (reg s 0) := e.buffers.salt
    have source := e.sourceRead _ (.inl rfl) ne
    obtain ⟨w,q,arm,headers,keep⟩ := check39 e atV (by rw [mem];exact hd)
    rw [mem] at keep
    split
    next yes =>
      rw [if_pos yes] at arm
      obtain ⟨u,run,ready⟩ := words48 e arm headers g ne source
      exact ⟨u,.cons (.body p) (.cons (.body q) run),ready.atSite,ready.headers,ready.filled,
        fun i hi => (ready.keeps i hi).trans (keep i hi)⟩
    next no =>
      rw [if_neg no] at arm
      obtain ⟨u,run,r,d,filled⟩ := moveAll e (.inl rfl) arm g ne (by decide) source
      exact ⟨u,.cons (.body p) (.cons (.body q) (.cons (.body run) (.done _))),r,
        headers.keep e d (by decide) (by decide) (by decide),filled,fun i hi =>
        (d.delta.payload (k:=896) e.stack (by decide) (by decide) (by decide) i hi).trans (keep i hi)⟩

def selectLog64 (base : Address) (s : State) : List Segment :=
  [.body (testLog64 base)] ++
    if (reg s 1) = 0 then [] else
      [.body (checkLog65 base s)] ++
        if both s 896 (reg s 1) then wordsLog74 base s (reg s 1)
        else [.body (loopLog base s (reg s 1) 896 78)]

theorem select64 (e : Entry os base s) (h : At base s t 256)
    (hd : Headers s t.mem) (clear : Cleared s t.mem 896) :
    ∃ u, Outer (win os) base t (selectLog64 base s) u ∧
      Ready base s t u (reg s 1) 896 840 90 := by
  obtain ⟨v,p,atV,mem⟩ := test64 e h
  unfold selectLog64
  split
  next null =>
    rw [if_pos null] at atV
    refine ⟨v,.cons (.body p) (.done _),atV,?_,?_,?_⟩
    · rw [mem];exact hd
    · rw [mem];exact Filled.zero null clear
    · rw [mem];exact fun _ _ => rfl
  next ne =>
    rw [if_neg ne] at atV
    have g : Source (bottom s) 1200 (reg s 1) := e.buffers.ikm
    have source := e.sourceRead _ (.inr rfl) ne
    obtain ⟨w,q,arm,headers,keep⟩ := check65 e atV (by rw [mem];exact hd)
    rw [mem] at keep
    split
    next yes =>
      rw [if_pos yes] at arm
      obtain ⟨u,run,ready⟩ := words74 e arm headers g ne source
      exact ⟨u,.cons (.body p) (.cons (.body q) run),ready.atSite,ready.headers,ready.filled,
        fun i hi => (ready.keeps i hi).trans (keep i hi)⟩
    next no =>
      rw [if_neg no] at arm
      obtain ⟨u,run,r,d,filled⟩ := moveAll e (.inr rfl) arm g ne (by decide) source
      exact ⟨u,.cons (.body p) (.cons (.body q) (.cons (.body run) (.done _))),r,
        headers.keep e d (by decide) (by decide) (by decide),filled,fun i hi =>
        (d.delta.payload (k:=840) e.stack (by decide) (by decide) (by decide) i hi).trans (keep i hi)⟩

end Quic.HkdfExtract.ARM64
