"""Run the proof checks from the original update rule, with no downloads."""
import records
import classify
import extras

if __name__=='__main__':
    records.check()
    classify.report()
    extras.check()
    print('All Python proof checks passed.')
