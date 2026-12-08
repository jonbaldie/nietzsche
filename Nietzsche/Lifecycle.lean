/-
  Lifecycle theorems: Nietzsche's life dates and their arithmetic
  consequences for the corpus.

  Dates: born 15 October 1844, Röcken; appointed to the Basel chair of
  classical philology in February 1869, aged 24; resigned in 1879;
  collapsed in Turin, January 1889 (traditionally 3 January); died
  25 August 1900, Weimar.  See README §3 for notes.
-/

import Nietzsche.Corpus

namespace Nietzsche

/-- Born 15 October 1844. -/
def born : Date := ⟨1844, 10, 15⟩

/-- Basel appointment, February 1869.  Exact day unrecorded; any February
    day gives the same completed age. -/
def baselAppointment : Date := ⟨1869, 2, 1⟩

/-- Year of resignation from the Basel chair. -/
def resigned : Nat := 1879

/-- Collapse, January 1889.  Any January day gives the same completed age. -/
def collapse : Date := ⟨1889, 1, 3⟩

/-- Died 25 August 1900. -/
def died : Date := ⟨1900, 8, 25⟩

theorem age_at_basel : ageAt born baselAppointment = 24 := rfl

theorem age_at_collapse : ageAt born collapse = 44 := rfl

theorem age_at_death : ageAt born died = 55 := rfl

/-- Year difference to death is 56; the last birthday was October 1899. -/
theorem death_year_difference : died.year - born.year = 56 := rfl

/-- Year difference to collapse is 45; the last birthday was October 1888. -/
theorem collapse_year_difference : collapse.year - born.year = 45 := rfl

/-- Ten calendar years from appointment to resignation. -/
theorem professor_tenure_years : resigned - baselAppointment.year = 10 := rfl

/-- First publication year minus birth year (a year difference, not a
    completed age: he was 27 or 28 when *Die Geburt der Tragödie*
    appeared in 1872). -/
theorem first_publication_year_difference :
    birthOfTragedy.firstPublished - born.year = 28 := rfl

/-- Every work first published 1872–1889 appeared before his death year. -/
theorem publications_before_death :
    allLT died.year (pubYears worksPublished1872to1889) = true := rfl

/-- Every work in the corpus was composed by the collapse year (1888 or earlier). -/
theorem composed_by_collapse : allLE collapse.year (composedYears allPublishedWorks) = true := rfl

/-- *Götzendämmerung* is published after the collapse but before death:
    written 1888, published 1889. -/
theorem twilight_status : twilightOfIdols.status = .afterCollapse := rfl

theorem twilight_published_in_collapse_year :
    twilightOfIdols.firstPublished = collapse.year := rfl

/-- Eleven of the twelve lifetime works were published before the collapse year;
    only *Götzendämmerung* (1889) was not. -/
def worksPublishedBeforeCollapse : List Work :=
  worksPublished1872to1889.filter fun w => decide (w.firstPublished < collapse.year)

theorem before_collapse_count : worksPublishedBeforeCollapse.length = 11 := rfl

/-- All three post-collapse works were composed in 1888, before the collapse,
    although published in 1895 and 1908. -/
theorem post_collapse_works_composed_before_collapse :
    composedYears postCollapseWorks = [1888, 1888, 1888] := rfl

/-- *Der Antichrist* and *Nietzsche contra Wagner* (1895) appeared while he was
    alive but incapacitated: their status is `afterCollapse`, not `posthumous`. -/
theorem antichrist_status : antichrist.status = .afterCollapse := rfl

theorem first_after_collapse_publications_before_death :
    antichrist.firstPublished < died.year ∧
      nietzscheContraWagner.firstPublished < died.year := by decide

/-- *Ecce Homo* alone is strictly posthumous, published eight years after death. -/
theorem ecce_status : ecceHomo.status = .posthumous := rfl

theorem ecce_published_after_death : ecceHomo.firstPublished > died.year := by decide

theorem longest_posthumous_delay : ecceHomo.firstPublished - died.year = 8 := rfl

end Nietzsche
